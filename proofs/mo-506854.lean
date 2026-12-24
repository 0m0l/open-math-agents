import OMAStatements.S_mo_506854

namespace OMA.S_mo_506854
noncomputable section
open Classical Filter

universe u

/- The unlifted example lives in Type. A copy means the image of an
   induced self-embedding. We first isolate two sufficient properties of
   a proper ultrafilter. Every copy must contain a large set of fixed
   points, and every large set must contain a copy. -/

def Emb {X : Type} (R : X → X → Prop) (f : X → X) : Prop :=
  Function.Injective f ∧ ∀ x y, R x y ↔ R (f x) (f y)

theorem fromUltra {X : Type} {R : X → X → Prop} (U : Ultrafilter X)
    (fixed : ∀ f, Emb R f → {x | f x = x} ∈ U)
    (into : ∀ A ∈ U, Shrinkable R A) :
    Indecomposable R ∧ ¬ ∃ A, Shrinkable R A ∧ Shrinkable R Aᶜ := by
  have large : ∀ A, Shrinkable R A → A ∈ U := by
    rintro A ⟨f, hi, ha, he⟩
    apply Filter.mem_of_superset (f := (U : Filter X)) (fixed f ⟨hi, he⟩)
    intro x hx
    exact (show f x = x from hx) ▸ ha x
  constructor
  · intro A
    exact (U.mem_or_compl_mem A).imp (into A) (into Aᶜ)
  · rintro ⟨A, h, k⟩
    obtain ⟨x, hx, hn⟩ := Filter.nonempty_of_mem
      (f := (U : Filter X)) (inter_mem (large A h) (large Aᶜ k))
    exact hn hx

theorem liftShrink {X : Type} (R : X → X → Prop) (A : Set (ULift.{u} X)) :
    Shrinkable (fun x y : ULift.{u} X => R x.down y.down) A ↔
    Shrinkable R (ULift.up ⁻¹' A) := by
  constructor
  · rintro ⟨f, hi, ha, he⟩
    refine ⟨fun x => (f ⟨x⟩).down, ?_, fun x => ha ⟨x⟩, fun x y => he ⟨x⟩ ⟨y⟩⟩
    exact ULift.down_injective.comp (hi.comp ULift.up_injective)
  · rintro ⟨f, hi, ha, he⟩
    refine ⟨fun x => ⟨f x.down⟩, ?_, fun x => ha x.down, fun x y => he x.down y.down⟩
    exact ULift.up_injective.comp (hi.comp ULift.down_injective)

theorem disprove {X : Type} [Infinite X] (R : X → X → Prop) (U : Ultrafilter X)
    (fixed : ∀ f, Emb R f → {x | f x = x} ∈ U)
    (into : ∀ A ∈ U, Shrinkable R A) :
    ¬ (type_of% @OMA.S_mo_506854.main.{u}) := by
  intro yes
  obtain ⟨ind, bad⟩ := fromUltra U fixed into
  have h : Indecomposable (fun x y : ULift.{u} X => R x.down y.down) :=
    fun A => (ind (ULift.up ⁻¹' A)).imp (liftShrink R A).mpr (liftShrink R Aᶜ).mpr
  obtain ⟨A, ha, hb⟩ := yes _ _ inferInstance h
  exact bad ⟨_, (liftShrink R A).mp ha, (liftShrink R Aᶜ).mp hb⟩

/- Coding labels by matrices. We work with words of length ω over an
   alphabet of row and column symbols. Every countable coloring has
   a monochromatic family varying freely at one coordinate, with a
   common initial segment before that coordinate. -/

theorem fan {T : Type} [Nonempty T] (c : (ℕ → T) → ℕ) :
    ∃ g : T → ℕ → T, ∃ n i, (∀ x, c (g x) = i) ∧
      (∀ x y k, k < n → g x k = g y k) ∧ (∀ x, g x n = x) := by
  by_contra hn
  have step (n : ℕ) (s : ℕ → T) :
      ∃ t, ∀ w : ℕ → T, (∀ k, k < n → w k = s k) → w n = t → c w ≠ n := by
    by_contra! bad
    choose g hg using bad
    exact hn ⟨g, n, n, fun t => (hg t).2.2,
      fun x y k hk => ((hg x).1 k hk).trans ((hg y).1 k hk).symm,
      fun t => (hg t).2.1⟩
  choose t ht using step
  let seq : ℕ → ℕ → T := Nat.rec (fun _ => Classical.ofNonempty)
    (fun n s k => if k = n then t n s else s k)
  have stable (m k : ℕ) (hk : k < m) : seq m k = seq (k+1) k := by
    induction m, hk using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      change (if k = m then t m (seq m) else seq m k) = _
      rw [if_neg (by omega), ih]
  let w := fun k => seq (k+1) k
  have hw (n) : w n = t n (seq n) := by
    change (if n = n then _ else _) = _
    rw [if_pos rfl]
  exact ht (c w) (seq (c w)) w (fun k h => (stable _ k h).symm) (hw _) rfl

inductive Letter (A : Type) where
  | row (x : A)
  | col (s : Finset A)

abbrev Word (A : Type) := ℕ → Letter A

structure Family (A : Type) where
  ok : Finset A → Prop
  pair : ∀ x y : A, x ≠ y → ok {x,y}
  wide : ∀ s, ok s → ∃ x ∈ s, ∃ y ∈ s, x ≠ y

namespace Family

variable {A B : Type} (F : Family A) (G : Family B)

def entry (p q : Letter A) : Prop :=
  ∃ x s, p = .row x ∧ q = .col s ∧ F.ok s ∧ x ∈ s

def lex (p q : Word A) : Prop :=
  ∃ n, (∀ k, k < n → p k = q k) ∧ F.entry (p n) (q n)

theorem atDiff {p q : Word A} {n : ℕ} (he : ∀ k, k < n → p k = q k) (hn : p n ≠ q n) :
    F.lex p q ↔ F.entry (p n) (q n) := by
  refine ⟨?_, fun e => ⟨n, he, e⟩⟩
  rintro ⟨m, hm, e⟩
  rcases lt_trichotomy m n with h|h|h
  · obtain ⟨x, s, hx, hs, -⟩ := e
    exact absurd (hx.symm.trans ((he m h).trans hs)) (by simp)
  · exact h ▸ e
  · exact (hn (hm n h)).elim

theorem fan_entry {g : Letter A → Word A} {n}
    (he : ∀ x y k, k < n → g x k = g y k) (hn : ∀ x, g x n = x)
    {s : Finset A} (hs : F.ok s) (x : A) :
    F.lex (g (.row x)) (g (.col s)) ↔ x ∈ s := by
  rw [F.atDiff (he _ _) (by simp [hn])]
  simp [hn, entry, hs]

/- When layer order is reversed, the comparison reads the complement
   of the transpose. Project at the first coordinate where row images
   differ. All valid column images share the earlier prefix. Two rows
   tied here would force every separating column to have their symbol.
   A third row with a different symbol contradicts this by varying the
   incidence at that row. -/

def oriented (d : Bool) (p q : Word A) : Prop :=
  if d then F.lex p q else ¬ F.lex q p

def site (d : Bool) (p q : Letter A) : Prop :=
  if d then F.entry p q else ¬ F.entry q p

theorem atSite {p q : Word A} {n : ℕ} (he : ∀ k, k < n → p k = q k) (hn : p n ≠ q n)
    (d : Bool) : F.oriented d p q ↔ F.site d (p n) (q n) := by
  cases d
  · exact not_congr (F.atDiff (fun k h => (he k h).symm) (Ne.symm hn))
  · exact F.atDiff he hn

variable [Infinite A]

theorem separate {x y z : A} (h : x ≠ y) (u : z ≠ x) (v : z ≠ y) (b : Prop) :
    ∃ s, F.ok s ∧ x ∈ s ∧ y ∉ s ∧ (z ∈ s ↔ b) := by
  by_cases hb : b
  · exact ⟨_, F.pair x z u.symm, by simp, by simp [h.symm,v.symm], by simp [hb]⟩
  · obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset ({x,y,z} : Finset A)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨_, F.pair x w (Ne.symm hw.1), by simp, by simp [h.symm,(Ne.symm hw.2.1)],
      by simp [hb,u,(Ne.symm hw.2.2)]⟩

def Trace : Prop :=
  ∃ f : A ↪ B, ∀ s, F.ok s → ∃ t, G.ok t ∧ ∀ x, x ∈ s ↔ f x ∈ t

theorem project (r : A → Word B) (c : Finset A → Word B) (d : Bool)
    (rep : ∀ s, F.ok s → ∀ x, x ∈ s ↔ G.oriented d (r x) (c s)) :
    ∃ a : A → Letter B, ∃ b : Finset A → Letter B, Function.Injective a ∧
      ∀ s, F.ok s → ∀ x, a x ≠ b s → (x ∈ s ↔ G.site d (a x) (b s)) := by
  have someDiff : ∃ n, ∃ x y, r x n ≠ r y n := by
    by_contra! e
    obtain ⟨x⟩ := (inferInstance : Nonempty A)
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset ({x} : Finset A)
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({x,y} : Finset A)
    simp at hy hz
    obtain ⟨s, hs, hx, hn, -⟩ := F.separate (Ne.symm hy) hz.1 hz.2 False
    apply hn
    rw [rep s hs, show r y = r x from funext (fun k => e k y x)]
    exact (rep s hs x).mp hx
  let n := Nat.find someDiff
  have hpre (k) (hk : k < n) (x y) : r x k = r y k := by
    by_contra hu
    exact Nat.find_min someDiff hk ⟨x,y,hu⟩
  have matchPre (s) (hs : F.ok s) (x) (k) (hk : k < n) : r x k = c s k := by
    by_contra he
    have ex : ∃ i, r x i ≠ c s i := ⟨k, he⟩
    let i := Nat.find ex
    have hi : i < n := lt_of_le_of_lt (Nat.find_min' ex he) hk
    have hh (y) : y ∈ s ↔ G.site d (r x i) (c s i) := by
      rw [rep s hs]
      have hi' : r y i ≠ c s i := (hpre i hi y x).symm ▸ Nat.find_spec ex
      rw [G.atSite (fun j hj => (hpre j (lt_trans hj hi) y x).trans
        (not_not.mp (Nat.find_min ex hj))) hi', hpre i hi y x]
    obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset s
    obtain ⟨w,hw,-⟩ := F.wide _ hs
    exact hz ((hh z).mpr ((hh w).mp hw))
  have hit (s) (hs : F.ok s) (x) (hne : r x n ≠ c s n) :=
    (rep s hs x).trans (G.atSite (matchPre s hs x) hne d)
  refine ⟨fun x => r x n, fun s => c s n, ?_, hit⟩
  intro x y he
  change r x n = r y n at he
  by_contra hxy
  obtain ⟨p,q,hpq⟩ := Nat.find_spec someDiff
  have ez : ∃ z, r z n ≠ r x n := by
    by_contra! h
    exact hpq ((h p).trans (h q).symm)
  obtain ⟨z,hz⟩ := ez
  obtain ⟨s,hs,hx,hy,hb⟩ := F.separate hxy (fun h => hz (h ▸ rfl))
    (fun h => hz (h ▸ he.symm)) (¬ G.site d (r z n) (r x n))
  by_cases hh : r x n = c s n
  · have heq := hit s hs z (hh ▸ hz)
    rw [← hh] at heq
    exact (iff_not_self (heq.symm.trans hb))
  · have hh' := hit s hs y (he ▸ hh)
    rw [← he] at hh'
    exact hy (hh'.mpr ((hit s hs x hh).mp hx))

/- After projection only symbol collisions can hide an incidence.
   Disjoint two-point columns exclude a fit into the dual. In a direct
   fit each row goes to a row and each allowed column goes to a column,
   giving an exact trace of the target set family. -/

theorem trace (r : A → Word B) (c : Finset A → Word B) (d : Bool)
    (rep : ∀ s, F.ok s → ∀ x, x ∈ s ↔ G.oriented d (r x) (c s)) :
    F.Trace G := by
  obtain ⟨a,b,ha,h⟩ := F.project G r c d rep
  cases d
  · exfalso
    let e := Infinite.natEmbedding A
    let s := fun n : ℕ => ({e (2*n+1), e (2*n+2)} : Finset A)
    have good (n) : F.ok (s n) := F.pair _ _ (e.injective.ne (by omega))
    have inj : Function.Injective (fun n => b (s n)) := by
      intro n m hnm
      by_contra ne
      have same (x) (hx : x ∈ s n) (hy : x ∉ s m) : a x = b (s n) := by
        by_contra hh
        have e1 := (h _ (good n) x hh).mp hx
        rw [show b (s n) = b (s m) from hnm] at e1 hh
        exact hy ((h _ (good m) x hh).mpr e1)
      have eq := ha ((same (e (2*n+1)) (by simp [s]) (by simp [s]; omega)).trans
        (same (e (2*n+2)) (by simp [s]) (by simp [s]; omega)).symm)
      exact absurd (e.injective eq) (by omega)
    have fin : {t | G.entry t (a (e 0))}.Finite := by
      cases h0 : a (e 0) with
      | row => simp [entry]
      | col t =>
        apply (t.finite_toSet.image Letter.row).subset
        rintro z ⟨y,s',rfl,hs,-,hy⟩
        cases hs
        exact ⟨_, hy, rfl⟩
    apply Set.infinite_range_of_injective inj
    apply (fin.insert (a (e 0))).subset
    rintro z ⟨n,rfl⟩
    by_cases hn : a (e 0) = b (s n)
    · exact Or.inl hn.symm
    · right
      apply of_not_not
      intro hno
      have ht := (h _ (good n) (e 0) hn).mpr hno
      simp [s] at ht
  · have row (x) : ∃ y, a x = .row y := by
      obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset ({x} : Finset A)
      obtain ⟨w,hw⟩ := Infinite.exists_notMem_finset ({x,z} : Finset A)
      simp at hz hw
      have hit (s) (hs : F.ok s) (hx : x ∈ s) (hne : a x ≠ b s) : ∃ y, a x = .row y := by
        obtain ⟨y, _, hy, -⟩ := (show G.entry (a x) (b s) from (h s hs x hne).mp hx)
        exact ⟨_,hy⟩
      by_cases h1 : a x = b {x,z}
      · have h2 : a z ≠ b {x,z} := by simpa [← h1, ha.eq_iff] using hz
        obtain ⟨y,t,_,he,-⟩ := (show G.entry _ _ from
          (h _ (F.pair x z (Ne.symm hz)) z h2).mp (by simp))
        have h3 : a x ≠ b {x,w} := by
          intro h3
          have hh := (h _ (F.pair x w (Ne.symm hw.1)) z (by rw [← h3,h1]; exact h2))
          rw [← h3,h1] at hh
          have hz' := hh.mpr ((h _ (F.pair x z (Ne.symm hz)) z h2).mp (by simp))
          simp [hz, (Ne.symm hw.2)] at hz'
        exact hit _ (F.pair x w (Ne.symm hw.1)) (by simp) h3
      · exact hit _ (F.pair x z (Ne.symm hz)) (by simp) h1
    choose f hf using row
    have fi : Function.Injective f := by
      intro x y hxy
      exact ha (by rw [hf,hf,hxy])
    refine ⟨⟨f,fi⟩, ?_⟩
    intro s hs
    obtain ⟨x,hx,y,hy,ne⟩ := F.wide s hs
    have hit : ∃ x ∈ s, a x ≠ b s := by
      by_contra! hn
      exact ne (ha ((hn x hx).trans (hn y hy).symm))
    obtain ⟨z,hz,he⟩ := hit
    obtain ⟨w,t,_,ht,hok,_⟩ := (show G.entry _ _ from (h _ hs z he).mp hz)
    refine ⟨t, hok, ?_⟩
    intro p
    have hq : p ∈ s ↔ G.entry (a p) (b s) := h _ hs p (by simp [hf,ht])
    simpa [hf,ht,entry,hok] using hq

end Family

/- Encode a finite list of directed relations by finite subsets.
   Twenty markers form the unique largest column. Trace maps therefore
   permute the markers. The number of markers in each other column
   identifies its purpose. Separate left and right copies of a vertex
   encode direction, and a matching identifies corresponding copies. -/

namespace Coding
abbrev Row (A : Type) := Fin 20 ⊕ (Bool × A)
abbrev Graph (A : Type) := Fin 10 → A → A → Prop
variable {A B : Type}

def tag (n : ℕ) : Finset (Row A) :=
  (Finset.univ.filter (fun i : Fin 20 => i.val < n)).image Sum.inl

def pt (d : Bool) (x : A) : Row A := Sum.inr (d,x)

theorem cardTag {n : ℕ} (h : n ≤ 20) : (tag (A := A) n).card = n := by
  unfold tag
  rw [Finset.card_image_of_injective _ Sum.inl_injective]
  symm
  refine (Finset.card_range n).symm.trans ?_
  apply Finset.card_bij (s := Finset.range n) (fun i hi => (⟨i, by
    have := Finset.mem_range.mp hi
    omega⟩ : Fin 20))
  · intro i hi
    simp [Finset.mem_range.mp hi]
  · intro i hi j hj h
    exact congrArg Fin.val h
  · intro i hi
    simp at hi
    exact ⟨i.val, Finset.mem_range.mpr hi, rfl⟩

@[simp] theorem pt_tag (n : ℕ) (d) (x : A) : pt d x ∉ tag n := by simp [pt, tag]

def spec (D : Graph A) (n : ℕ) (x y : Row A) : Prop :=
    (n = 3 ∧ ∃ a, x = pt false a ∧ y = x) ∨
    (n = 4 ∧ ∃ a, x = pt true a ∧ y = x) ∨
    (n = 5 ∧ ∃ a, x = pt false a ∧ y = pt true a) ∨
    (∃ k a b, n = 6 + (k : Fin 10).val ∧ D k a b ∧ x = pt false a ∧ y = pt true b)

theorem specFacts {D : Graph A} {n x y} (h : spec D n x y) :
    3 ≤ n ∧ n ≤ 15 ∧ x ∉ tag 20 ∧ y ∉ tag 20 := by
  rcases h with ⟨rfl,a,rfl,rfl⟩|⟨rfl,a,rfl,rfl⟩|⟨rfl,a,rfl,rfl⟩|⟨k,a,b,rfl,_,rfl,rfl⟩ <;>
    simp; omega

def code (D : Graph A) : Family (Row A) where
  ok s := s.card = 2 ∨ s = tag 20 ∨ ∃ n x y, spec D n x y ∧ s = insert x (insert y (tag n))
  pair x y h := Or.inl (by simp [h])
  wide := by
    intro s h
    have hs : 1 < s.card := by
      rcases h with h|rfl|⟨n,x,y,h,rfl⟩
      · omega
      · rw [cardTag (by decide)]; decide
      · have := specFacts h
        have hc := Finset.card_le_card
          (show tag n ⊆ insert x (insert y (tag n)) from
            fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
        rw [cardTag (by omega)] at hc
        omega
    exact Finset.one_lt_card.mp hs

theorem palette {D : Graph A} {s} (hs : (code D).ok s) (hc : 20 ≤ s.card) :
    s = tag 20 := by
  rcases hs with h|h|⟨n,x,y,h,rfl⟩
  · omega
  · exact h
  · have := specFacts h
    have h1 := Finset.card_insert_le x (insert y (tag n))
    have h2 := Finset.card_insert_le y (tag n) (α := Row A)
    rw [cardTag (by omega)] at h2
    omega

theorem cap {x y : Row A} {n : ℕ} (_h : n ≤ 20) (hx : x ∉ tag 20) (hy : y ∉ tag 20) :
    insert x (insert y (tag (A := A) n)) ∩ tag 20 = tag n := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_insert]
  have hz : z ∈ tag n → z ∈ tag 20 := by
    intro he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    simp [tag]
  grind

theorem transport {D : Graph A} {E : Graph B} {f : Row A ↪ Row B}
    (ht : ∀ s, (code D).ok s → ∃ t, (code E).ok t ∧ ∀ x, x ∈ s ↔ f x ∈ t) :
    ∀ n x y, spec D n x y → ∃ u v, spec E n u v ∧
      (f x = u ∨ f x = v) ∧ (f y = u ∨ f y = v) := by
  obtain ⟨t,hok,he⟩ := ht (tag 20) (Or.inr (Or.inl rfl))
  have sub : (tag 20).map f ⊆ t := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    exact (he x).mp hx
  have hc := Finset.card_le_card sub
  rw [Finset.card_map,cardTag (by decide)] at hc
  obtain rfl := palette hok hc
  have onto := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_map, cardTag (by decide),cardTag (by decide)])
  intro n x y h
  obtain ⟨hlo,hhi,hx,hy⟩ := specFacts h
  obtain ⟨s,hs,hs'⟩ := ht (insert x (insert y (tag n))) (Or.inr (Or.inr ⟨_,_,_,h,rfl⟩))
  have eq : (tag n).map f = s ∩ tag 20 := by
    rw [← cap (by omega : n ≤ 20) hx hy, ← onto]
    ext z
    simp only [Finset.mem_map, Finset.mem_inter]
    constructor
    · rintro ⟨p,⟨hp,hq⟩,rfl⟩
      exact ⟨(hs' p).mp hp, p,hq,rfl⟩
    · rintro ⟨hp,p,hq,rfl⟩
      exact ⟨p,⟨(hs' p).mpr hp,hq⟩,rfl⟩
  have num := congrArg Finset.card eq
  rw [Finset.card_map,cardTag (by omega)] at num
  rcases hs with h2|rfl|⟨k,u,v,hk,rfl⟩
  · have := Finset.card_le_card (show s ∩ tag 20 ⊆ s from Finset.inter_subset_left)
    omega
  · rw [Finset.inter_self,cardTag (by decide)] at num
    omega
  obtain ⟨_,hh,hu,hv⟩ := specFacts hk
  rw [cap (by omega : k ≤ 20) hu hv,cardTag (by omega)] at num
  subst k
  rw [cap (by omega : n ≤ 20) hu hv] at eq
  have dest (p) (hp : p ∉ tag 20) (hm : p ∈ insert x (insert y (tag (A := A) n))) :
      f p = u ∨ f p = v := by
    have hf := (hs' p).mp hm
    rw [Finset.mem_insert,Finset.mem_insert,← eq] at hf
    have hn : p ∉ tag n := by
      intro hh'
      apply hp
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hh'
      rw [← hi]
      simp [tag]
    simpa [hn] using hf
  exact ⟨_,_,hk,dest x hx (by simp),dest y hy (by simp)⟩

theorem mono {D : Graph A} {E : Graph B} (tr : (code D).Trace (code E)) :
    ∃ f : A → B, ∀ k x y, D k x y → E k (f x) (f y) := by
  obtain ⟨r,hr⟩ := tr
  have hl (x : A) : ∃ a, r (pt false x) = pt false a := by
    obtain ⟨u,v,h,h1,-⟩ := transport hr 3 _ _ (Or.inl ⟨rfl,x,rfl,rfl⟩)
    rcases h with ⟨_,a,rfl,rfl⟩|⟨h,-⟩|⟨h,-⟩|⟨k,a,b,h,-⟩
    · exact ⟨a, or_self_iff.mp h1⟩
    all_goals omega
  have hu (x : A) : ∃ a, r (pt true x) = pt true a := by
    obtain ⟨u,v,h,h1,-⟩ := transport hr 4 _ _ (Or.inr (Or.inl ⟨rfl,x,rfl,rfl⟩))
    rcases h with ⟨h,-⟩|⟨_,a,rfl,rfl⟩|⟨h,-⟩|⟨k,a,b,h,-⟩
    · omega
    · exact ⟨a, or_self_iff.mp h1⟩
    all_goals omega
  choose f hf using hl
  have ht (x) : r (pt true x) = pt true (f x) := by
    obtain ⟨b,hb⟩ := hu x
    obtain ⟨u,v,h,h1,h2⟩ := transport hr 5 _ _ (Or.inr (Or.inr (Or.inl ⟨rfl,x,rfl,rfl⟩)))
    rw [hf] at h1
    rw [hb] at h2 ⊢
    rcases h with ⟨h,-⟩|⟨h,-⟩|⟨_,a,rfl,rfl⟩|⟨k,a,c,h,-⟩
    · omega
    · omega
    · simp [pt] at h1 h2
      rw [h1,h2]
    · omega
  refine ⟨f, ?_⟩
  intro k x y hxy
  obtain ⟨u,v,h,h1,h2⟩ := transport hr _ _ _
    (Or.inr (Or.inr (Or.inr ⟨k,x,y,rfl,hxy,rfl,rfl⟩)))
  rw [hf] at h1
  rw [ht] at h2
  rcases h with ⟨h,-⟩|⟨h,-⟩|⟨h,-⟩|⟨l,a,b,h,he,rfl,rfl⟩
  · omega
  · omega
  · omega
  · simp [pt] at h1 h2
    rwa [show k = l by omega,h1,h2]

/- Use the finite power set hierarchy above ℕ. A marked point determines
   a graph on all levels up to its own. A homomorphism fixes the natural
   numbers, then the levels, then every set by positive and negative
   membership. The mark recovers the point. -/

def Tree : ℕ → Type
  | 0 => ℕ
  | n+1 => Set (Tree n)

abbrev Point := Σ n, Tree n
abbrev Small (k : ℕ) := {p : Point // p.1 ≤ k}

def node {k : ℕ} (n : ℕ) (h : n ≤ k) (x : Tree n) : Small k :=
  ⟨⟨n,x⟩,h⟩

def base {k : ℕ} (m : ℕ) : Small k := node 0 (Nat.zero_le _) m

instance (k : ℕ) : Infinite (Small k) :=
  Infinite.of_injective base (by
    intro x y h
    have he := congrArg Subtype.val h
    exact (Sigma.mk.inj_iff.mp he).2 |> eq_of_heq)

def has (x y : Point) : Prop :=
  ∃ (i : ℕ) (a : Tree i) (b : Set (Tree i)), x = ⟨i,a⟩ ∧ y = ⟨i+1,b⟩ ∧ a ∈ b

theorem has_iff (i : ℕ) (a : Tree i) (b : Set (Tree i)) :
    has ⟨i,a⟩ ⟨i+1,b⟩ ↔ a ∈ b := by
  refine ⟨?_, fun h => ⟨i,a,b,rfl,rfl,h⟩⟩
  rintro ⟨j,x,y,e,f,h⟩
  obtain rfl : i = j := (Sigma.mk.inj_iff.mp e).1
  obtain rfl : a = x := eq_of_heq (Sigma.mk.inj_iff.mp e).2
  obtain rfl : b = y := eq_of_heq (Sigma.mk.inj_iff.mp f).2
  exact h

def graph (p : Point) : Graph (Small p.1) := fun k x y =>
  match k.val with
  | 0 => x = base 0
  | 1 => ∃ n, x = base n ∧ y = base (n+1)
  | 2 => x = base y.val.1
  | 3 => has x.val y.val
  | 4 => ¬ has x.val y.val
  | _ => x.val = p

theorem rigid {p q : Point} (f : Small p.1 → Small q.1)
    (h : ∀ k x y, graph p k x y → graph q k (f x) (f y)) : p = q := by
  have nums (n : ℕ) : f (base n) = base n := by
    induction n with
    | zero => exact h 0 _ (base 0) (show graph p 0 (base 0) _ from rfl)
    | succ n ih =>
      obtain ⟨m,hm,hn⟩ := (show ∃ m, f (base n) = base m ∧ f (base (n+1)) = base (m+1)
        from h 1 _ _ ⟨n,rfl,rfl⟩)
      rw [ih] at hm
      have : n = m := eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val hm)).2
      exact this.symm ▸ hn
  have level (x : Small p.1) : (f x).val.1 = x.val.1 := by
    have e : f (base x.val.1) = base (f x).val.1 := h 2 _ x rfl
    rw [nums] at e
    exact (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val e)).2).symm
  have fix (n : ℕ) (hn : n ≤ p.1) (a : Tree n) : (f (node n hn a)).val = ⟨n,a⟩ := by
    induction n with
    | zero => exact congrArg Subtype.val (nums a)
    | succ n ih =>
      let y := node (n+1) hn a
      obtain ⟨b, hb⟩ : ∃ b : Set (Tree n), (f y).val = ⟨n+1,b⟩ := by
        have hlev : (f y).val.1 = n+1 := level y
        generalize (f y).val = z at *
        obtain ⟨i,b⟩ := z
        change i = n+1 at hlev
        subst i
        exact ⟨b,rfl⟩
      have hab : (a : Set (Tree n)) = b := by
        apply Set.ext
        intro z
        have hn' : n ≤ p.1 := by omega
        let x := node n hn' z
        have rel : has x.val y.val ↔ has (f x).val (f y).val :=
          ⟨h 3 x y, fun t => by by_contra hn; exact h 4 x y hn t⟩
        rw [hb,show (f x).val = ⟨n,z⟩ from ih hn' z] at rel
        exact (has_iff n z a).symm.trans (rel.trans (has_iff n z b))
      rw [← hab] at hb
      exact hb
  have hp : (f ⟨p,le_rfl⟩).val = q := h 5 ⟨p,le_rfl⟩ (base 0) rfl
  exact (fix _ le_rfl p.2).symm.trans hp

abbrev Index (p : Point) := Word (Row (Small p.1))
def matrix (p : Point) := (code (graph p)).lex

theorem distinguish {C : Type} [Countable C] (p : Point) (c : Index p → C) :
    ∃ w, ∀ q (u v : Index p → Index q) (d : Bool),
      (∀ x y, c x = c w → c y = c w →
        (matrix p x y ↔ (code (graph q)).oriented d (u x) (v y))) → p = q := by
  let e := (Countable.exists_injective_nat C).choose
  have he : Function.Injective e := (Countable.exists_injective_nat C).choose_spec
  let : Nonempty (Letter (Row (Small p.1))) := ⟨.col ∅⟩
  obtain ⟨g,n,i,hc,hp,hn⟩ := fan (fun x => e (c x))
  have cc (a) : c (g a) = c (g (.col ∅)) := he ((hc a).trans (hc _).symm)
  refine ⟨g (.col ∅), ?_⟩
  intro q u v d h
  let : Infinite (Row (Small p.1)) := Infinite.of_injective (pt false)
    (by intro x y h; simpa [pt] using h)
  have tr := Family.trace (code (graph p)) (code (graph q))
    (fun x => u (g (.row x))) (fun s => v (g (.col s))) d (by
      intro s hs x
      exact ((code (graph p)).fan_entry hp hn hs x).symm.trans (h _ _ (cc _) (cc _)))
  obtain ⟨f,hf⟩ := mono tr
  exact rigid f hf

end Coding

/- Vertices have finite packets indexed by ports. Each occupied port
   is an input or a witness. The first Boolean in a label selects P
   (false) or Q (true). A witness side is guard (false) or data (true).
   Its bit chooses which half of the test carries the requirement. -/

abbrev Lab (X : Type) := Bool × X

structure Frame (X P : Type) where
  r : X → ℕ
  v : X → P
  key : Lab X ↪ Coding.Point

variable {X P T : Type} {B : Frame X P}

abbrev Ix (B : Frame X P) (l : Lab X) := Coding.Index (B.key l)

structure Mark (B : Frame X P) where
  lab : Lab X
  layer : ℕ
  idx : Ix B lab

namespace Mark

def pos (a : Mark B) (l : Lab X) : Ix B l :=
  if h : a.lab = l then h ▸ a.idx else fun _ => .col ∅

@[simp] theorem pos_mk (l : Lab X) (n) (w : Ix B l) :
    pos (B := B) ⟨l,n,w⟩ l = w := by simp [pos]

def wins (a b : Mark B) : Prop :=
  a.lab = b.lab ∧
    ((a.layer < b.layer ∧ Coding.matrix (B.key a.lab) a.idx (b.pos a.lab)) ∨
     (b.layer < a.layer ∧ ¬ Coding.matrix (B.key b.lab) b.idx (a.pos b.lab)))

theorem asymm {a b : Mark B} (h : a.wins b) : ¬ b.wins a := by
  unfold wins at *
  intro h'
  rcases h.2 with ⟨h,h1⟩|⟨h,h1⟩ <;> rcases h'.2 with ⟨g,g1⟩|⟨g,g1⟩
  · omega
  · exact g1 h1
  · exact h1 g1
  · omega

theorem diff {a b : Mark B} (h : a.wins b) : a.layer ≠ b.layer := by
  rcases h.2 with ⟨h,_⟩|⟨h,_⟩ <;> omega

theorem read {a b : Mark B} {l} (ha : a.lab = l) (hb : b.lab = l)
    {d : Bool} (hd : d = decide (a.layer < b.layer)) (hn : a.layer ≠ b.layer) :
    a.wins b ↔ (Coding.code (Coding.graph (B.key l))).oriented d (a.pos l) (b.pos l) := by
  obtain ⟨u,m,x⟩ := a
  obtain ⟨v,n,y⟩ := b
  change u = l at ha
  change v = l at hb
  subst u v d
  change m ≠ n at hn
  rcases lt_or_gt_of_ne hn with h|h <;>
    simp [wins,h,not_lt.mpr h.le,Family.oriented,Coding.matrix]

theorem decode {C : Type} [Countable C] {l : Lab X}
    (c : Ix B l → C) (a b : Ix B l → Mark B)
    (h : ∀ x y, c x = c y →
      if Coding.matrix (B.key l) x y then (a x).wins (b y) else (b y).wins (a x))
    (layers : ∀ x y, c x = c y → (a x).layer = (a y).layer ∧ (b x).layer = (b y).layer)
    (w : Ix B l)
    (hw : ∀ q (u v : Ix B l → Coding.Index q) (d : Bool),
      (∀ x y, c x = c w → c y = c w →
        (Coding.matrix (B.key l) x y ↔ (Coding.code (Coding.graph q)).oriented d (u x) (v y))) →
        B.key l = q) :
    (a w).lab = l := by
  have same (x y) (e : c x = c y) :
      (a x).lab = (b y).lab ∧ (a x).layer ≠ (b y).layer := by
    have z := h x y e
    split at z
    · exact ⟨z.1,(diff z)⟩
    · exact ⟨z.1.symm,(diff z).symm⟩
  let k := (a w).lab
  symm
  apply B.key.injective
  apply hw (B.key k) (fun x => (a x).pos k) (fun y => (b y).pos k)
    (decide ((a w).layer < (b w).layer))
  intro x y hx hy
  have e := hx.trans hy.symm
  have left : (a x).lab = k := (same x w hx).1.trans (same w w rfl).1.symm
  have right : (b y).lab = k := (same w y hy.symm).1.symm
  rw [← read left right (by rw [(layers x w hx).1,(layers y w hy).2]) (same x y e).2]
  have z := h x y e
  split at z
  · exact iff_of_true (by assumption) z
  · exact iff_of_false (by assumption) (asymm z)

end Mark

structure Plan (X P : Type) where
  q : Set ℕ
  tags : ℕ → Set P
  K : ℕ → Set X
  L : Finset X

def current (B : Frame X P) (D : X → Plan X P) (l : Lab X) (side bit : Bool)
    (n : ℕ) (x : X) : Prop :=
  let i := B.r l.2
  if side then
    if bit then
      if l.1 then l.2 ∉ (D x).L ∨ x = l.2 else l.2 ∈ (D x).L ∨ x = l.2
    else True
  else
    if l.1 then i < n ∧ n ≤ B.r x ∧ (bit = true ∨ l.2 ∉ (D x).K i)
    else bit = true ∨ i ∉ (D x).q ∨ B.v l.2 ∉ (D x).tags i

abbrev IHst (X T : Type) := T → Option X
abbrev WHst (T : Type) := T → Option (Option (Bool × ℕ))

inductive Role (B : Frame X P) (T : Type)
  | blank
  | inp (hist : IHst X T)
  | wit (a : Mark B) (side bit : Bool) (hist : WHst T)

abbrev Packet (B : Frame X P) (T : Type) := P → Role B T

variable [LinearOrder T]

def reading {Y : Type} (h : T → Option Y) (v : Y) (t : T) (z : Y) : Prop :=
  (v = z ∧ ∀ q, q ≤ t → h q = none) ∨
    ∃ s, s ≤ t ∧ h s = some z ∧ ∀ q, s < q → q ≤ t → h q = none

def check (B : Frame X P) (D : X → Plan X P) (x z : X) (i : IHst X T) (a : Mark B)
    (s b : Bool) (h : WHst T) : Prop :=
  current B D a.lab s b (B.r z) x ∧
    ∀ t, (i t ≠ none ∨ h t ≠ none) → ∀ y b' n,
      reading i x t y → reading h (some (b,B.r z)) t (some (b',n)) →
      current B D a.lab s b' n y

def localRel (D : X → Plan X P) (x y : X) : Role B T → Role B T → Prop
  | .inp i, .wit a s b h => check B D x y i a s b h
  | .wit a s b h, .inp i => s = true ∧ check B D y x i a s b h
  | .wit a _ _ _, .wit b _ _ _ => a.wins b
  | _, _ => False

def dom (p : Packet B T) : Set P := {a | p a ≠ .blank}

def relation (D : X → Plan X P) (p : X → Packet B T) (x y : X) : Prop :=
  (dom (p x) ∩ dom (p y)).Nonempty ∧
    ∀ i ∈ dom (p x), i ∈ dom (p y) → localRel D x y (p x i) (p y i)

def consistent (p : Packet B T) : Prop :=
  ∀ i j a b s t e f h k, p i = .wit a s e h → p j = .wit b t f k → a.lab = b.lab → e = f

def listed (p : Packet B T) (l : Lab X) : Prop :=
  ∃ i a s b h, p i = .wit a s b h ∧ a.lab = l

def supports (p : Packet B T) (i : P) (a : Mark B) : Prop :=
  ∃ s b h, p i = .wit a s b h

def arrow (D : X → Plan X P) (p : X → Packet B T) (x y : X) (i : P) :=
  localRel D x y (p x i) (p y i)

def oneWay (D : X → Plan X P) (p : X → Packet B T) (u z : X) (i : P) :=
  arrow D p u z i ∧ ¬ arrow D p z u i

def twoWay (D : X → Plan X P) (p : X → Packet B T) (x z : X) (i : P) :=
  arrow D p x z i ∧ arrow D p z x i

variable {D : X → Plan X P} {p : X → Packet B T}

theorem hasOne {u z : X} (h : relation D p u z) (hn : ¬ relation D p z u) :
    ∃ i ∈ dom (p u), oneWay D p u z i := by
  by_contra hn'
  refine hn ⟨?_, ?_⟩
  · obtain ⟨i,h1,h2⟩ := h.1
    exact ⟨i,h2,h1⟩
  · intro i hz hu
    by_contra hi
    exact hn' ⟨i,hu,h.2 i hu hz,hi⟩

theorem hasTwo {x z : X} (h : relation D p x z) (hr : relation D p z x) :
    ∃ i ∈ dom (p x), twoWay D p x z i := by
  obtain ⟨i,h1,h2⟩ := h.1
  exact ⟨i,h1,h.2 i h1 h2,hr.2 i h2 h1⟩

theorem oneMark {u z : X} {i} (h : oneWay D p u z i) : ∃ a, supports (p z) i a := by
  unfold oneWay arrow at h
  cases e : p z i with
  | blank => cases ex : p u i <;> simp [ex,e,localRel] at h
  | wit a s b k => exact ⟨_,s,b,k,e⟩
  | inp j =>
    cases hu : p u i <;> simp [e,hu,localRel] at h
    exact (h.2 h.1.2).elim

theorem twoMark {x z w : X} {i} (h : twoWay D p x z i) (g : twoWay D p x w i)
    (ar : relation D p z w ∨ relation D p w z) : ∃ a, supports (p z) i a := by
  unfold twoWay arrow at h g
  cases e : p z i with
  | blank => cases ex : p x i <;> simp [e,ex,localRel] at h
  | wit a s b k => exact ⟨_,s,b,k,e⟩
  | inp j =>
    have hz : i ∈ dom (p z) := by simp [dom,e]
    cases ex : p x i with
    | blank | inp => simp [ex,e,localRel] at h
    | wit a s b k =>
      cases ew : p w i with
      | blank => simp [ex,ew,localRel] at g
      | inp l =>
        have hw : i ∈ dom (p w) := by simp [dom,ew]
        rcases ar with r|r
        · have := r.2 i hz hw
          simp [e,ew,localRel] at this
        · have := r.2 i hw hz
          simp [e,ew,localRel] at this
      | wit a' s' b' k' =>
        simp [ex,ew,localRel] at g
        exact (Mark.asymm g.1 g.2).elim

theorem sees {x z : X} {i} {a b} (ha : supports (p x) i a) (hb : supports (p z) i b)
    (r : relation D p x z) : a.wins b := by
  obtain ⟨s,e,h,he⟩ := ha
  obtain ⟨t,f,k,hk⟩ := hb
  have := r.2 i (by simp [dom,he]) (by simp [dom,hk])
  simpa [he,hk,localRel] using this

theorem getGuard {u z : X} {i} {a} (ha : supports (p z) i a)
    (h : oneWay D p u z i) (hn : ¬ listed (p u) a.lab) :
    ∃ b k, p z i = .wit a false b k ∧ current B D a.lab false b (B.r z) u := by
  obtain ⟨s,b,k,he⟩ := ha
  unfold oneWay arrow at h
  cases e : p u i with
  | blank => simp [he,e,localRel] at h
  | inp j =>
    cases s <;> simp [he,e,localRel] at h
    exact ⟨b,k,he,h.1⟩
  | wit w t c l =>
    simp [he,e,localRel] at h
    exact (hn ⟨i,w,t,c,l,e,h.1.1⟩).elim

theorem getData {x z : X} {i} {a} (ha : supports (p z) i a)
    (h : twoWay D p x z i) :
    ∃ b k, p z i = .wit a true b k ∧ current B D a.lab true b (B.r z) x := by
  obtain ⟨s,b,k,he⟩ := ha
  unfold twoWay arrow at h
  cases e : p x i with
  | blank => simp [he,e,localRel] at h
  | inp j =>
    cases s <;> simp [he,e,localRel] at h
    exact ⟨b,k,he,h.1⟩
  | wit w t c l =>
    simp [he,e,localRel] at h
    exact (Mark.asymm h.1 h.2).elim

/- An array has one-way links from the guard, two-way links from the
   data, and prescribed orientations between layers. In the image, at
   each index choose two layers reusing the same two ports. Color by
   these choices and by the four target layers. The same monochromatic
   family decodes both witness labels. -/

def test (B : Frame X P) (D : X → Plan X P) (l : Lab X) (u x : X) :=
  ∃ n b, current B D l false b n u ∧ current B D l true b n x

def array (B : Frame X P) (R : X → X → Prop) (l : Lab X) (u x : X) :=
  ∃ z : ℕ → Ix B l → X,
    (∀ n i, R u (z n i) ∧ ¬ R (z n i) u ∧ R x (z n i) ∧ R (z n i) x) ∧
    ∀ n m, n < m → ∀ i j,
      if Coding.matrix (B.key l) i j then R (z n i) (z m j) else R (z m j) (z n i)

theorem transportArray {R : X → X → Prop} {l u x} {f : X → X} (emb : Emb R f)
    (a : array B R l u x) : array B R l (f u) (f x) := by
  obtain ⟨z,h,g⟩ := a
  refine ⟨fun n i => f (z n i), ?_, ?_⟩
  · intro n i
    simp only [← emb.2]
    exact h n i
  · intro n m e i j
    simp only [← emb.2]
    exact g n m e i j

theorem certify {l u x} (fin : ∀ y, (dom (p y)).Finite) (con : ∀ y, consistent (p y))
    (a : array B (relation D p) l u x) (hn : ¬ listed (p u) l) : test B D l u x := by
  obtain ⟨z,links,cross⟩ := a
  let I := ↥(dom (p u))
  let J := ↥(dom (p x))
  let _ : Finite I := (fin u).to_subtype
  let _ : Finite J := (fin x).to_subtype
  have pair (w) (n) : ∃ t : I × J,
      oneWay D p u (z n w) t.1.val ∧ twoWay D p x (z n w) t.2.val := by
    obtain ⟨h1,h2,h3,h4⟩ := links n w
    obtain ⟨i,hi,hu⟩ := hasOne h1 h2
    obtain ⟨j,hj,hx⟩ := hasTwo h3 h4
    exact ⟨(⟨i,hi⟩,⟨j,hj⟩),hu,hx⟩
  choose t ht using pair
  have step (w) : ∃ n m, n < m ∧ t w n = t w m := by
    obtain ⟨n,m,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (t w)
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨_,_,h,e⟩
    · exact ⟨_,_,h,e.symm⟩
  choose n m hnm using step
  let v := fun i => z (n i) i
  let w := fun i => z (m i) i
  let q := fun i => t i (n i)
  have av (i) : oneWay D p u (v i) (q i).1.val ∧ twoWay D p x (v i) (q i).2.val :=
    ht i (n i)
  have aw (i) : oneWay D p u (w i) (q i).1.val ∧ twoWay D p x (w i) (q i).2.val :=
    by unfold q; rw [(hnm i).2]; exact ht i (m i)
  have comp (i) : relation D p (v i) (w i) ∨ relation D p (w i) (v i) := by
    have h := cross _ _ (hnm i).1 i i
    split at h
    · exact Or.inl h
    · exact Or.inr h
  choose a ha using fun i => oneMark (av i).1
  choose b hb using fun i => oneMark (aw i).1
  choose e he using fun i => twoMark (av i).2 (aw i).2 (comp i)
  choose f hf using fun i => twoMark (aw i).2 (av i).2 (comp i).symm
  let color := fun i => (q i, n i, m i, (a i).layer, (b i).layer, (e i).layer, (f i).layer)
  obtain ⟨i,hi⟩ := Coding.distinguish (B.key l) color
  have align (j k) (h : color j = color k) :
      q j = q k ∧ n j = n k ∧ m j = m k ∧ (a j).layer = (a k).layer ∧
      (b j).layer = (b k).layer ∧ (e j).layer = (e k).layer ∧ (f j).layer = (f k).layer :=
    by simpa only [color,Prod.mk.injEq] using h
  have hits (j k) (h : color j = color k) :
      if Coding.matrix (B.key l) j k then relation D p (v j) (w k) else
        relation D p (w k) (v j) :=
    cross _ _ (by rw [(align j k h).2.1]; exact (hnm k).1 : n j < m k) j k
  have ag : (a i).lab = l := by
    refine Mark.decode color a b ?_ (fun j k h =>
      ⟨(align j k h).2.2.2.1, (align j k h).2.2.2.2.1⟩) i hi
    intro j k h
    have hj := ha j
    rw [(align j k h).1] at hj
    have h' := hits j k h
    split <;> split at h' <;> first | contradiction | exact sees hj (hb k) h' | exact sees (hb k) hj h'
  have eg : (e i).lab = l := by
    refine Mark.decode color e f ?_ (fun j k h => (align j k h).2.2.2.2.2) i hi
    intro j k h
    have hj := he j
    rw [(align j k h).1] at hj
    have h' := hits j k h
    split <;> split at h' <;> first | contradiction | exact sees hj (hf k) h' | exact sees (hf k) hj h'
  obtain ⟨d,h,hh,gu⟩ := getGuard (ha i) (av i).1 (by rw [ag]; exact hn)
  obtain ⟨d',k,hk,da⟩ := getData (he i) (av i).2
  have eq := con (v i) _ _ _ _ _ _ _ _ _ _ hh hk (ag.trans eg.symm)
  rw [ag] at gu
  rw [eg,← eq] at da
  exact ⟨_,_,gu,da⟩

/- Stack level ultrafilters over a nonprincipal ultrafilter on ℕ.
   For many levels and points a, the two arrays force the name a to
   occur at its image and forbid that occurrence unless a is fixed. -/

def stack (D : Ultrafilter ℕ) (W : ℕ → Ultrafilter X) : Ultrafilter X := D.bind W

theorem stack_mem {D : Ultrafilter ℕ} {W : ℕ → Ultrafilter X} {A : Set X} :
    A ∈ stack D W ↔ ∀ᶠ n in (D : Filter ℕ), ∀ᶠ x in (W n : Filter X), x ∈ A := by
  rfl

structure Control (B : Frame X P) (D : X → Plan X P) (p : X → Packet B T)
    (F : Ultrafilter ℕ) (V : Ultrafilter P) (W : ℕ → Ultrafilter X) : Prop where
  finite : ∀ y, (dom (p y)).Finite
  con : ∀ y, consistent (p y)
  q : ∀ y, (D y).q ∈ F
  tags : ∀ y i, (D y).tags i ∈ V
  K : ∀ y i, i < B.r y → (D y).K i ∈ W i
  level : ∀ i, ∀ᶠ a in (W i : Filter X), B.r a = i
  proj : ∀ i s, s ∈ V → ∀ᶠ a in (W i : Filter X), B.v a ∈ s
  free : ∀ i y, ∀ᶠ a in (W i : Filter X), Disjoint (dom (p y)) (dom (p a))
  avoid : ∀ i y b, ∀ᶠ a in (W i : Filter X), ¬ listed (p y) (b,a)
  arrays : ∀ y a b, Disjoint (dom (p y)) (dom (p a)) → (b = true → B.r a < B.r y) →
    array B (relation D p) (b,a) y a

variable {F : Ultrafilter ℕ} {V : Ultrafilter P} {W : ℕ → Ultrafilter X}

theorem forceP {a u x} (h : test B D (false,a) u x)
    (hq : B.r a ∈ (D u).q) (hv : B.v a ∈ (D u).tags (B.r a)) :
    a ∈ (D x).L ∨ x = a := by
  obtain ⟨n,b,h1,h2⟩ := h
  cases b <;> simp [current,hq,hv] at h1 h2
  exact h2

theorem forceQ {a y x} (h : test B D (true,a) y x) :
    B.r a < B.r y ∧
    (a ∈ (D y).K (B.r a) → (a ∈ (D x).L ∨ x = a) → x = a) := by
  obtain ⟨n,b,h1,h2⟩ := h
  simp [current] at h1 h2
  refine ⟨lt_of_lt_of_le h1.1 h1.2.1, ?_⟩
  intro hk hx
  have hb := h1.2.2.resolve_right (not_not.mpr hk)
  subst b
  simp at h2
  tauto

theorem fixed (c : Control B D p F V W) (f : X → X) (emb : Emb (relation D p) f) :
    {x | f x = x} ∈ stack F W := by
  obtain ⟨t,_⟩ := (c.level 0).exists
  apply stack_mem.mpr
  filter_upwards [show (D (f t)).q ∈ (F : Filter ℕ) from c.q _] with i hi
  obtain ⟨y,hy⟩ := (c.level (i+1)).exists
  have step : ∀ᶠ a in (W i : Filter X),
      i < B.r (f y) ∧ (a ∈ (D (f y)).K i → f a = a) := by
    filter_upwards [c.level i,c.free i t,c.free i y,c.avoid i (f t) false,
      c.avoid i (f y) true,c.proj i _ (c.tags (f t) i)] with a ha ht h' nt ny hv
    have P1 := certify c.finite c.con
      (transportArray emb (c.arrays t a false ht (by simp))) nt
    have Q1 := certify c.finite c.con
      (transportArray emb (c.arrays y a true h' (by omega))) ny
    have g := forceP P1 (by rwa [ha]) (by rwa [ha])
    have eq := forceQ Q1
    rw [ha] at eq
    exact ⟨eq.1,fun hk => eq.2 hk g⟩
  obtain ⟨_,ih,_⟩ := step.exists
  filter_upwards [step,show (D (f y)).K i ∈ (W i : Filter X) from c.K _ _ ih]
    with a h ha using h.2 ha

/- The port set is ω₁. A large set of ports contains all points closed
   under a countable-valued map on finite subsets. These sets are
   unbounded and closed under countable intersections. -/

namespace Ports
open Cardinal

abbrev Port := (Cardinal.aleph.{0} 1).ord.ToType

theorem sizePort : Cardinal.mk Port = Cardinal.aleph 1 := by
  rw [mk_toType, card_ord]

instance : Uncountable Port := by
  rw [← Cardinal.aleph0_lt_mk_iff, sizePort]
  exact Cardinal.aleph0_lt_aleph_one

theorem small (a : Port) : (Set.Iio a).Countable := by
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff, ← Cardinal.lt_aleph_one_iff]
  change Cardinal.mk {p : Port // p < a} < Cardinal.aleph 1
  rw [← Ordinal.card_typein (α := Port) (r := (· < ·)) a, ← Cardinal.lt_ord]
  have := Ordinal.typein_lt_type (α := Port) (· < ·) a
  rwa [Ordinal.type_toType] at this

theorem above {s : Set Port} (hs : s.Countable) : ∃ p, ∀ q ∈ s, q < p := by
  by_contra! h
  have ss : Set.univ ⊆ ⋃ q ∈ s, insert q (Set.Iio q) := by
    intro a _
    obtain ⟨q,hq,h⟩ := h a
    exact Set.mem_biUnion hq (h.eq_or_lt)
  exact Set.not_countable_univ ((hs.biUnion (fun q _ => (small q).insert _)).mono ss)

def bounded (s : Finset Port) (a : Port) := ∀ q ∈ s, q < a

theorem subcount {u : Set Port} (hu : u.Countable) :
    {s : Finset Port | ∀ q ∈ s, q ∈ u}.Countable := by
  let _ := hu.to_subtype
  let f : Finset u → Finset Port := fun t => t.image Subtype.val
  apply (Set.countable_range f).mono
  intro t ht
  refine ⟨t.subtype (· ∈ u),?_⟩
  ext i
  simp [f]
  exact fun h => ht i h

structure Law where
  box : Finset Port → Set Port
  ct : ∀ s, (box s).Countable

def closed (L : Law) (a : Port) :=
  ∀ s, bounded s a → ∀ q ∈ L.box s, q < a

def big (C : Set Port) : Prop := ∃ L, ∀ a, closed L a → a ∈ C

theorem growth (L : Law) (p : Port) :
    ∃ q, p < q ∧ ∀ s, bounded s p → ∀ y ∈ L.box s, y < q := by
  obtain ⟨q,h⟩ := above (((subcount (small p)).biUnion (fun s _ => L.ct s)).insert p)
  exact ⟨q,h _ (Set.mem_insert _ _),fun s hs y hy => h y
    (Set.mem_insert_of_mem _ (Set.mem_biUnion hs hy))⟩

theorem big_high {C} (h : big C) (p : Port) : ∃ q ∈ C, p < q := by
  obtain ⟨L,hL⟩ := h
  choose f hf using growth L
  let a : ℕ → Port := fun n => f^[n] p
  have next (n) : a (n+1) = f (a n) := Function.iterate_succ_apply' f n p
  have mono : StrictMono a := strictMono_nat_of_lt_succ fun n => by rw [next]; exact (hf (a n)).1
  let U := {q | ∀ n, a n < q}
  have hU : U.Nonempty := by
    obtain ⟨q,hq⟩ := above (Set.countable_range a)
    exact ⟨q, fun n => hq _ ⟨n,rfl⟩⟩
  let q := wellFounded_lt.min U hU
  have hq : ∀ n, a n < q := wellFounded_lt.min_mem U hU
  refine ⟨q,hL q ?_, hq 0⟩
  intro s hs x hx
  have co (y) (hy : y < q) : ∃ n, y < a n := by
    by_contra! bad
    have hu : y ∈ U := fun n => lt_of_lt_of_le (mono (Nat.lt_succ_self n)) (bad _)
    exact wellFounded_lt.not_lt_min U hu hy
  have aux (t : Finset Port) (ht : bounded t q) : ∃ n, bounded t (a n) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp [bounded]⟩
    | @insert y t _ ih =>
      obtain ⟨n,hn⟩ := ih fun z hz => ht z (Finset.mem_insert_of_mem hz)
      obtain ⟨m,hm⟩ := co y (ht _ (Finset.mem_insert_self ..))
      refine ⟨max n m, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hm.trans_le (mono.monotone (le_max_right _ _))
      · exact (hn z hz).trans_le (mono.monotone (le_max_left _ _))
  obtain ⟨n,hn⟩ := aux _ hs
  exact ((hf (a n)).2 s hn x hx).trans (by rw [← next]; exact hq _)

def supLaw {I : Type} [Countable I] (L : I → Law) : Law where
  box s := ⋃ i, (L i).box s
  ct s := Set.countable_iUnion (fun i => (L i).ct s)

theorem big_all {I : Type} [Countable I] {C : I → Set Port} (h : ∀ i, big (C i)) :
    big {p | ∀ i, p ∈ C i} := by
  unfold big at h
  choose L hL using h
  exact ⟨supLaw L, fun p hp i => hL i _ (fun s hs x hx =>
    hp s hs _ (Set.mem_iUnion.mpr ⟨i,hx⟩))⟩

theorem big_and {C D} (hc : big C) (hd : big D) : big (C ∩ D) := by
  obtain ⟨L,hL⟩ := hc
  obtain ⟨M,hM⟩ := hd
  exact ⟨⟨fun s => L.box s ∪ M.box s,fun s => (L.ct s).union (M.ct s)⟩,
    fun p hp => ⟨hL p (fun s hs x h => hp _ hs _ (Or.inl h)),
      hM p (fun s hs x h => hp _ hs _ (Or.inr h))⟩⟩

theorem big_out {s : Set Port} (hs : s.Countable) : big sᶜ := by
  refine ⟨⟨fun _ => s,fun _ => hs⟩,fun p hp h => ?_⟩
  exact (lt_irrefl p) (hp ∅ (by simp [bounded]) p h)

/- A parameter consists of a large set C and a paint function. A guess
   places a specified finite pattern outside C. A rule requests guesses
   from families of patterns that avoid arbitrary countable sets.
   Allocate disjoint supports by recursion, then take closed points. -/

abbrev Ink := ℕ × ℕ
structure Pat where
  s : Finset Port
  value : ↥s → Ink

theorem many (s : Finset Port) : {w : Pat | w.s ⊆ s}.Countable := by
  let I := ↥s.powerset
  let f : (Σ t : I, (↥(t.val) → Ink)) → Pat := fun z => ⟨z.1.val,z.2⟩
  apply (Set.countable_range f).mono
  rintro ⟨t,v⟩ ht
  exact ⟨⟨⟨t,Finset.mem_powerset.mpr ht⟩,v⟩,rfl⟩

structure Req where
  ok : Pat → Prop
  rich : ∀ u : Set Port, u.Countable → ∃ w, ok w ∧ ∀ p ∈ w.s, p ∉ u

structure Param where
  C : Set Port
  large : big C
  paint : Port → Ink

def guesses (a : Param) (w : Pat) : Prop :=
  ∀ p (hp : p ∈ w.s), p ∉ a.C ∧ a.paint p = w.value ⟨p,hp⟩

structure Rule extends Law where
  tasks : Finset Port → Set Req
  manyTasks : ∀ s, (tasks s).Countable

def obey (a : Param) (R : Rule) :=
  ∀ c ∈ a.C, closed R.toLaw c ∧ ∀ s, bounded s c → ∀ r ∈ R.tasks s,
    ∃ w, r.ok w ∧ bounded w.s c ∧ guesses a w

theorem distribute (R : Rule) :
    ∃ _e : (Σ s, ↥(R.tasks s)) ↪ Port, True := by
  have emb (s) : Nonempty (↥(R.tasks s) ↪ ℕ) := by
    have := (R.manyTasks s).to_subtype
    obtain ⟨f,hf⟩ := Countable.exists_injective_nat ↥(R.tasks s)
    exact ⟨⟨f,hf⟩⟩
  have le : Cardinal.mk (Finset Port × ℕ) ≤ Cardinal.mk Port := by
    rw [mk_prod, lift_id, lift_id, mk_finset_of_infinite, mk_nat]
    exact (mul_le_mul' (le_refl (Cardinal.mk Port)) (aleph0_le_mk Port)).trans (mul_eq_self (aleph0_le_mk Port)).le
  obtain ⟨g⟩ := (show Nonempty ((Finset Port × ℕ) ↪ Port) from le)
  refine ⟨⟨fun x => g (x.1,(emb x.1).some x.2), ?_⟩, trivial⟩
  rintro ⟨s,r⟩ ⟨t,q⟩ eq
  have h := g.injective eq
  obtain rfl : s = t := congrArg Prod.fst h
  exact congrArg (Sigma.mk s) ((emb s).some.injective (congrArg Prod.snd h))

theorem fill {I : Type} (e : I ↪ Port) (r : I → Req) :
    ∃ f : I → Pat, (∀ i, (r i).ok (f i)) ∧
      (∀ i p, p ∈ (f i).s → e i < p) ∧
      (∀ i j p, p ∈ (f i).s → p ∈ (f j).s → i = j) := by
  let rel (i j : I) := e i < e j
  have wf : WellFounded rel := InvImage.wf e wellFounded_lt
  have prev (i) : Countable {j // rel j i} := by
    let _ := (small (e i)).to_subtype
    exact Function.Injective.countable (f := fun j : {j // rel j i} =>
      (⟨e j.val,j.property⟩ : ↥(Set.Iio (e i)))) (by
        intro j k h
        exact Subtype.ext (e.injective (congrArg Subtype.val h)))
  let ban (i) (g : ∀ j, rel j i → Pat) : Set Port :=
    insert (e i) (Set.Iio (e i)) ∪ ⋃ j : {j // rel j i}, ↑(g _ j.property).s
  have hban (i) (g : ∀ j, rel j i → Pat) : (ban i g).Countable := by
    let _ := prev i
    exact ((small _).insert _).union (Set.countable_iUnion fun j => (g _ j.property).s.countable_toSet)
  let step (i) (g : ∀ j, rel j i → Pat) := ((r i).rich _ (hban i g)).choose
  let f := wf.fix (C := fun _ => Pat) step
  have ok (i) : (r i).ok (f i) ∧ ∀ p ∈ (f i).s, p ∉ ban i (fun j _ => f j) := by
    have ee : f i = step i (fun j _ => f j) := wf.fix_eq (C := fun _ => Pat) step i
    rw [ee]
    exact ((r i).rich _ (hban i (fun j _ => f j))).choose_spec
  refine ⟨f, fun i => (ok i).1, ?_, ?_⟩
  · intro i p hp
    by_contra! h
    exact (ok i).2 p hp (Or.inl h.eq_or_lt)
  · intro i j p hi hj
    rcases lt_trichotomy (e i) (e j) with h|h|h
    · exact ((ok j).2 p hj (Or.inr (Set.mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩))).elim
    · exact e.injective h
    · exact ((ok i).2 p hi (Or.inr (Set.mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩))).elim

theorem possible (R : Rule) : ∃ a, obey a R := by
  let I := Σ s, ↥(R.tasks s)
  obtain ⟨e,_⟩ := distribute R
  obtain ⟨f,ok,top,dis⟩ := fill e (fun i => i.2.val)
  let paint (p : Port) : Ink :=
    if hp : ∃ i, p ∈ (f i).s then (f hp.choose).value ⟨p,hp.choose_spec⟩ else (0,0)
  have hp (i : I) (p) (h : p ∈ (f i).s) : paint p = (f i).value ⟨p,h⟩ := by
    have ex : ∃ j, p ∈ (f j).s := ⟨i,h⟩
    unfold paint
    rw [dif_pos ex]
    have hi := dis i ex.choose p h ex.choose_spec
    subst i
    rfl
  let more (s : Finset Port) : Set Port :=
    ⋃ i : ↥(R.tasks s), ↑(f ⟨s,i⟩).s
  have hm (s) : (more s).Countable := by
    let _ := (R.manyTasks s).to_subtype
    exact Set.countable_iUnion fun i => (f ⟨s,i⟩).s.countable_toSet
  let hit (s : Finset Port) := {i : I | e i ∈ s}
  have hc (s) : (hit s).Countable := (s.finite_toSet.preimage e.injective.injOn).countable
  let aux (s) : Set Port := ⋃ i ∈ hit s, ↑(f i).s
  have ha (s) : (aux s).Countable := (hc s).biUnion fun i _ => (f i).s.countable_toSet
  let L : Law := ⟨fun s => R.box s ∪ more s ∪ aux s,
    fun s => ((R.ct s).union (hm s)).union (ha s)⟩
  let a : Param := ⟨{c | closed L c},⟨L,fun _ h => h⟩,paint⟩
  refine ⟨a,?_⟩
  intro c h
  change closed L c at h
  refine ⟨fun s hs p hp => h s hs p (Or.inl (Or.inl hp)), ?_⟩
  intro s hs r hr
  let i : I := ⟨s,⟨r,hr⟩⟩
  refine ⟨f i,ok i,?_,?_⟩
  · intro p h'
    exact h s hs p (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨r,hr⟩,h'⟩)))
  · intro p h'
    refine ⟨?_,hp i p h'⟩
    intro bad
    change closed L p at bad
    exact lt_irrefl p (bad {e i} (by simpa [bounded] using top i p h') p
      (Or.inr (Set.mem_biUnion (show i ∈ hit {e i} by simp [hit]) h')))

/- Merge rules using the union of the finite sets indexing their
   requirements. This proves countable closure and also allows a rule
   for every pattern supported below the first point of C. -/

def often (Y : Param → Prop) := ∀ R : Rule, ∃ a, obey a R ∧ Y a
def usual (Y : Param → Prop) := ∃ R : Rule, ∀ a, obey a R → Y a

theorem merge {I : Type} (s : I → Finset Port)
    (ct : ∀ t, {i | s i ⊆ t}.Countable) (R : I → Rule) :
    ∃ Q, ∀ a, obey a Q → ∀ i, (∀ c ∈ a.C, bounded (s i) c) → obey a (R i) := by
  let join {A : Type} (f : I → Finset Port → Set A) (t : Finset Port) : Set A :=
    ⋃ i ∈ {i | s i ⊆ t}, ⋃ u ∈ t.powerset, f i u
  have count {A : Type} (f : I → Finset Port → Set A) (hf : ∀ i u, (f i u).Countable)
      (t : Finset Port) : (join f t).Countable :=
    (ct t).biUnion fun i _ => t.powerset.countable_toSet.biUnion fun u _ => hf _ _
  let Q : Rule := ⟨⟨join (fun i => (R i).box),count _ (fun i => (R i).ct)⟩,
    join (fun i => (R i).tasks),count _ (fun i => (R i).manyTasks)⟩
  refine ⟨Q,?_⟩
  intro a ha i hi c hc
  have part (t) (h : bounded t c) : bounded (s i ∪ t) c := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (hi c hc p) (h p)
  have sub {A : Type} (f : I → Finset Port → Set A) (t : Finset Port) :
      f i t ⊆ join f (s i ∪ t) := by
    intro z hz
    exact Set.mem_biUnion (show i ∈ {j | s j ⊆ s i ∪ t} from Finset.subset_union_left)
      (Set.mem_biUnion (Finset.mem_powerset.mpr Finset.subset_union_right) hz)
  exact ⟨fun t h p hp => (ha c hc).1 _ (part _ h) p (sub (fun i => (R i).box) t hp),
    fun t h r hr => (ha c hc).2 _ (part _ h) r (sub (fun i => (R i).tasks) t hr)⟩

theorem usual_all {I : Type} [Countable I] {Y : I → Param → Prop} (h : ∀ i, usual (Y i)) :
    usual (fun a => ∀ i, Y i a) := by
  unfold usual at h
  choose R hR using h
  obtain ⟨Q,hQ⟩ := merge (fun _ => ∅) (fun _ => Set.to_countable _) R
  exact ⟨Q,fun a ha i => hR i _ (hQ _ ha i (by simp [bounded]))⟩

theorem usual.and {Y Z} (h : usual Y) (g : usual Z) : usual (fun a => Y a ∧ Z a) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := g
  obtain ⟨Q,hQ⟩ := merge (fun _ : Bool => ∅) (fun _ => Set.to_countable _)
    (fun b => if b then L else M)
  exact ⟨Q,fun a ha => ⟨hL _ (hQ a ha true (by simp [bounded])),
    hM _ (hQ a ha false (by simp [bounded]))⟩⟩

theorem usual.mono {Y Z} (h : usual Y) (f : ∀ a, Y a → Z a) : usual Z :=
  ⟨h.choose,fun a ha => f a (h.choose_spec a ha)⟩

theorem usual.some {Y} (h : usual Y) : ∃ a, Y a := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨a,ha⟩ := possible R
  exact ⟨a,hR a ha⟩

theorem usual_base (R) : usual (fun a => obey a R) := ⟨R,fun _ h => h⟩

theorem not_often {Y} : ¬ often Y ↔ usual (fun a => ¬ Y a) := by
  simp [often,usual]

theorem often_of_not {Y} (h : ¬ usual Y) : often (fun a => ¬ Y a) := by
  by_contra hn
  apply h
  simpa using not_often.mp hn

theorem often.meet {Y Z} (h : often Y) (g : usual Z) : ∃ a, Y a ∧ Z a := by
  obtain ⟨R,hR⟩ := g
  obtain ⟨a,ha,hy⟩ := h R
  exact ⟨a,hy,hR a ha⟩

theorem often.and {Y Z} (h : often Y) (g : usual Z) : often (fun a => Y a ∧ Z a) := by
  intro R
  obtain ⟨a,hy,hz,hr⟩ := h.meet (g.and (usual_base R))
  exact ⟨a,hr,hy,hz⟩

theorem often.mono {Y Z} (h : often Y) (f : ∀ a, Y a → Z a) : often Z := by
  intro R
  obtain ⟨a,ha,hy⟩ := h R
  exact ⟨a,ha,f a hy⟩

theorem restrict {C} (h : big C) : usual (fun a => a.C ⊆ C) := by
  obtain ⟨L,hL⟩ := h
  exact ⟨⟨L,fun _ => ∅,fun _ => Set.countable_empty⟩,fun a ha c hc => hL c (ha c hc).1⟩

theorem ask (r : Req) : usual fun a => ∀ c ∈ a.C, ∃ w, r.ok w ∧ bounded w.s c ∧ guesses a w :=
  ⟨⟨⟨fun _ => ∅,fun _ => Set.countable_empty⟩,fun _ => {r},fun _ => Set.countable_singleton _⟩,
    fun a ha c hc => (ha c hc).2 ∅ (by simp [bounded]) r rfl⟩

theorem topMem (a : Param) : a.C.Nonempty := by
  obtain ⟨p,hp⟩ := above Set.countable_empty
  obtain ⟨q,hq,_⟩ := big_high a.large p
  exact ⟨q,hq⟩

theorem available {Y} (h : often Y) :
    ∃ u : Set Port, u.Countable ∧ ∀ w : Pat, (∀ p ∈ w.s, p ∉ u) →
      often (fun a => Y a ∧ guesses a w) := by
  by_contra! bad
  let r : Req := ⟨fun w => ¬ often (fun a => Y a ∧ guesses a w),fun u hu => by
    obtain ⟨w,h1,h2⟩ := bad u hu
    exact ⟨w,h2,h1⟩⟩
  let I := {w : Pat // r.ok w}
  have ct (s) : {i : I | i.val.s ⊆ s}.Countable :=
    (many s).preimage Subtype.val_injective
  have no (i : I) : usual (fun a => ¬ (Y a ∧ guesses a i.val)) := not_often.mp i.property
  unfold usual at no
  choose R hr using no
  obtain ⟨Q,hq⟩ := merge (fun i : I => i.val.s) ct R
  obtain ⟨a,hy,ha,hg⟩ := h.meet ((usual_base Q).and (ask r))
  let p := wellFounded_lt.min a.C (topMem a)
  obtain ⟨w,hw,hb,hh⟩ := hg p (wellFounded_lt.min_mem _ _)
  have sub (c) (hc : c ∈ a.C) : bounded w.s c :=
    fun x hx => (hb x hx).trans_le (wellFounded_lt.min_le hc)
  exact hr ⟨w,hw⟩ _ (hq _ ha _ sub) ⟨hy,hh⟩

/- Thin arbitrary finite requests by removing a finite root. On the
   resulting positive family each individual port is usually absent. -/

theorem usual_true : usual (fun _ => True) :=
  (ask ⟨fun _ => True, fun _ _ => ⟨⟨∅,fun _ => (0,0)⟩,trivial,by simp⟩⟩).mono fun _ _ => trivial

theorem often.some {Y} (h : often Y) : ∃ a, Y a := by
  obtain ⟨a,ha,_⟩ := h.meet usual_true
  exact ⟨a,ha⟩

theorem often_piece {I : Type} [Countable I] {Y : I → Param → Prop}
    (h : often (fun a => ∃ i, Y i a)) : ∃ i, often (Y i) := by
  by_contra! no
  obtain ⟨a,⟨i,h1⟩,h2⟩ := h.meet (usual_all (fun i => not_often.mp (no i)))
  exact h2 i h1

def trim (w : Pat) (s : Finset Port) : Pat :=
  ⟨w.s \ s,fun p => w.value ⟨p.val,(Finset.mem_sdiff.mp p.property).1⟩⟩

def sparse (Y : Param → Prop) (w : Param → Pat) :=
  ∀ p, usual (fun a => Y a → p ∉ (w a).s)

theorem thin {Y} (h : often Y) (w : Param → Pat) :
    ∃ Z t, often Z ∧ (∀ a, Z a → Y a) ∧ sparse Z (fun a => trim (w a) t) := by
  obtain ⟨n,hn⟩ := often_piece (Y := fun n a => Y a ∧ (w a).s.card = n)
    (h.mono (fun _ ha => ⟨_,ha,rfl⟩))
  let grow (t : Finset Port) (a : Param) := Y a ∧ (w a).s.card = n ∧ t ⊆ (w a).s
  have ex : ∃ m : ℕ, ∃ t, often (grow t) ∧ n - t.card = m :=
    ⟨_,∅,hn.mono (fun a ha => ⟨ha.1,ha.2,Finset.empty_subset _⟩),rfl⟩
  obtain ⟨t,ht,eq⟩ := Nat.find_spec ex
  refine ⟨_,t,ht,fun _ ha => ha.1,?_⟩
  intro p
  by_contra no
  have g := (often_of_not no).mono (fun a h => Classical.not_imp.mp h)
  obtain ⟨a,⟨_,ha,sub⟩,hg⟩ := g.some
  have hin : p ∈ (w a).s ∧ p ∉ t := Finset.mem_sdiff.mp (not_not.mp hg)
  have hs : t.card < (w a).s.card := Finset.card_lt_card
    ⟨sub,fun k => hin.2 (k hin.1)⟩
  have inc : often (grow (insert p t)) := by
    apply g.mono
    rintro b ⟨⟨hy,hb,hsub⟩,hh⟩
    exact ⟨hy,hb,Finset.insert_subset (Finset.mem_sdiff.mp (not_not.mp hh)).1 hsub⟩
  have hle := Nat.find_min' ex ⟨_,inc,rfl⟩
  rw [Finset.card_insert_of_notMem hin.2] at hle
  omega

theorem sparse.avoid {Y w} (h : sparse Y w) (s : Set Port) (hs : s.Countable) :
    usual (fun a => Y a → ∀ p ∈ (w a).s, p ∉ s) := by
  let _ := hs.to_subtype
  exact (usual_all fun p : s => h p.val).mono (fun a g y p hp he => g ⟨p,he⟩ y hp)

def compatible (_a b : Param) (w : Pat) (G : Finset Port) :=
  guesses b w ∧ ∀ p ∈ G, p ∉ b.C

def add (w : Pat) (G : Finset Port) : Pat :=
  ⟨w.s ∪ G,fun p => if h : p.val ∈ w.s then w.value ⟨p.val,h⟩ else (0,0)⟩

theorem agree {w : Pat} {G t : Finset Port} {a b : Param}
    (hw : ∀ p ∈ w.s, p ∈ a.C) (ha : a.C ⊆ (t : Set Port)ᶜ)
    (hb : b.C ⊆ (t : Set Port)ᶜ) (h : guesses b (trim (add w G) t)) :
    compatible a b w G := by
  constructor
  · intro p hp
    have nt : p ∉ t := ha (hw p hp)
    have z := h p (by simp [trim,add,hp,nt])
    simpa [trim,add,hp] using z
  · intro p hp hu
    have nt : p ∉ t := hb hu
    exact (h p (by simp [trim,add,hp,nt])).1 hu

/- An increasing map into C fixes a large set. Use it both to rename
   ports and to move history times. The insertion point d comes first. -/

structure Shift (a : Param) where
  g : Port ↪ Port
  d : Port
  gd : ∀ p, g p ∈ a.C
  hd : d ∈ a.C
  miss : ∀ p, g p ≠ d
  fix : big {p | g p = p}

  mono : StrictMono g
  first : ∀ p, d < g p

theorem shift (a : Param) : Nonempty (Shift a) := by
  obtain ⟨d,hd⟩ := topMem a
  let sel (p : Port) (h : ∀ q, q < p → Port) : Set Port :=
    {x | x ∈ a.C ∧ d < x ∧ ∀ q hq, h q hq < x}
  have ex (p h) : (sel p h).Nonempty := by
    let _ := (small p).to_subtype
    obtain ⟨u,hu⟩ := above ((Set.countable_range (fun x : ↥(Set.Iio p) => h x.val x.property)).insert d)
    obtain ⟨x,hx,hux⟩ := big_high a.large u
    exact ⟨x,hx,(hu d (Or.inl rfl)).trans hux,fun q hq =>
      (hu _ (Or.inr ⟨⟨q,hq⟩,rfl⟩)).trans hux⟩
  let step (p h) := wellFounded_lt.min (sel p h) (ex p h)
  let g := wellFounded_lt.fix (C := fun _ : Port => Port) step
  have eq (p) : g p = step p (fun q _ => g q) := wellFounded_lt.fix_eq (C := fun _ => Port) step p
  have hg (p) : g p ∈ sel p (fun q _ => g q) := by
    rw [eq p]
    exact wellFounded_lt.min_mem _ _
  have mono : StrictMono g := fun i j h => (hg j).2.2 i h
  refine ⟨⟨⟨g,mono.injective⟩,d,fun p => (hg p).1,hd,fun p => (hg p).2.1.ne',?_,mono,
    fun p => (hg p).2.1⟩⟩
  have base : big {p | d < p ∧ ∀ i, i < p → g i < p} := by
    refine ⟨⟨fun s => insert d (g '' ↑s),fun s => (s.countable_toSet.image g).insert d⟩,?_⟩
    exact fun p hp => ⟨hp ∅ (by simp [bounded]) _ (Or.inl rfl),
      fun i hi => hp {i} (by simpa [bounded] using hi) _ (Or.inr ⟨i,by simp,rfl⟩)⟩
  obtain ⟨L,hL⟩ := big_and a.large base
  refine ⟨L,fun p hp => ?_⟩
  have hpp : p ∈ sel p (fun q _ => g q) := ⟨(hL _ hp).1,(hL _ hp).2.1,
    fun i hi => (hL _ hp).2.2 i hi⟩
  change g p = p
  apply le_antisymm
  · rw [eq p]
    exact wellFounded_lt.min_le hpp
  · have large (q : Port) : q ≤ g q := by
      refine wellFounded_lt.induction (C := fun q : Port => q ≤ g q) q ?_
      intro r ih
      by_contra! hn
      exact (not_lt.mpr (ih _ hn)) (mono hn)
    exact large p

/- Simultaneous selection. For each suitable final pattern, solutions
   for the earlier families have unions avoiding any prescribed countable
   set. Ask for a guess of one such union in the last family. -/

variable {I : Type} [Finite I]

def goodSet (S : Finset I) (Y : I → Param → Prop) (w : I → Param → Pat) (f : I → Param) :=
  (∀ i ∈ S, Y i (f i)) ∧
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → guesses (f i) (w j (f j)) ∧
    Disjoint (w i (f i)).s (w j (f j)).s

omit [Finite I] in
theorem collect (S : Finset I) (z : I → Pat)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (z i).s (z j).s) :
    ∃ t : Pat, t.s = S.biUnion (fun i => (z i).s) ∧
      ∀ a, guesses a t → ∀ i ∈ S, guesses a (z i) := by
  let s := S.biUnion (fun i => (z i).s)
  have ex (p : ↥s) : ∃ i ∈ S, p.val ∈ (z i).s := Finset.mem_biUnion.mp p.property
  choose f hf using ex
  refine ⟨⟨s,fun p => (z (f p)).value ⟨_,(hf p).2⟩⟩,rfl,?_⟩
  intro a ha i hi p hp
  let u : ↥s := ⟨p,Finset.mem_biUnion.mpr ⟨i,hi,hp⟩⟩
  have eq : f u = i := by
    by_contra hn
    exact Finset.disjoint_left.mp (h _ (hf u).1 _ hi hn) (hf u).2 hp
  have hv := ha p u.property
  refine ⟨hv.1,?_⟩
  have same (k : I) (e : k = i) (hk : p ∈ (z k).s) :
      (z k).value ⟨p,hk⟩ = (z i).value ⟨p,hp⟩ := by subst k; rfl
  exact hv.2.trans (same (f u) eq _)

theorem sparse.sub {Z Y : Param → Prop} {w} (h : sparse Y w) (g : ∀ a, Z a → Y a) :
    sparse Z w := fun p => (h p).mono fun a hx hz => hx (g a hz)

theorem together (S : Finset I) (Y : I → Param → Prop) (w : I → Param → Pat)
    (h : ∀ i, often (Y i)) (hw : ∀ i, sparse (Y i) (w i)) :
    ∃ f, goodSet S Y w f := by
  induction S using Finset.induction_on generalizing Y with
  | empty =>
    obtain ⟨a,_⟩ := usual_true.some
    exact ⟨fun _ => a,by simp [goodSet]⟩
  | @insert j S hj ih =>
    choose U hu using fun i => available (h i)
    let u := ⋃ i, U i
    have cu : u.Countable := Set.countable_iUnion fun i => (hu i).1
    let sub (t : Pat) (i : I) (a : Param) := Y i a ∧ guesses a t ∧ Disjoint (w i a).s t.s
    have make (t : Pat) (ht : ∀ p ∈ t.s, p ∉ u) :
        ∃ r : Req, ∀ a', r.ok a' → ∀ b, guesses b a' →
          ∃ f, goodSet S (sub t) w f ∧ ∀ i ∈ S, guesses b (w i (f i)) := by
      let ok := fun z : Pat => ∃ f, goodSet S (sub t) w f ∧
        ∀ b, guesses b z → ∀ i ∈ S, guesses b (w i (f i))
      suffices rich : ∀ v : Set Port, v.Countable → ∃ z, ok z ∧ ∀ p ∈ z.s, p ∉ v by
        refine ⟨⟨ok,rich⟩,?_⟩
        rintro z ⟨f,hf,hz⟩ b hb
        exact ⟨_,hf,hz b hb⟩
      intro v hv
      let W := fun i a => sub t i a ∧ ∀ p ∈ (w i a).s, p ∉ v
      have ho (i) : often (W i) := by
        have hh := (hu i).2 t (fun p hp h => ht p hp (Set.mem_iUnion.mpr ⟨i,h⟩))
        apply (hh.and ((hw i).avoid _ (t.s.countable_toSet.union hv))).mono
        rintro a ⟨⟨hy,hg⟩,hk⟩
        exact ⟨⟨hy,hg,Finset.disjoint_left.mpr (fun _ hp hm => hk hy _ hp (Or.inl hm))⟩,
          fun p hp hm => hk hy _ hp (Or.inr hm)⟩
      obtain ⟨f,hf,hg⟩ := ih W ho (fun i => (hw i).sub (fun _ h => h.1.1))
      obtain ⟨z,sz,hz⟩ := collect S (fun i => w i (f i)) (fun i hi k hk ne => (hg i hi k hk ne).2)
      refine ⟨z,⟨f,⟨fun i hi => (hf i hi).1,hg⟩,hz⟩,?_⟩
      intro p hp
      rw [sz] at hp
      obtain ⟨i,hi,e⟩ := Finset.mem_biUnion.mp hp
      exact (hf i hi).2 p e
    let J := {t : Pat // ∀ p ∈ t.s, p ∉ u}
    choose r hr using fun t : J => make t.val t.property
    let Q : Rule := ⟨⟨fun _ => ∅,fun _ => Set.countable_empty⟩,
      fun s => r '' {i : J | i.val.s ⊆ s},
      fun s => ((many s).preimage Subtype.val_injective).image _⟩
    obtain ⟨b,hz,hu',hb⟩ := (h j).meet (((hw j).avoid _ cu).and (usual_base Q))
    let i : J := ⟨w j b,hu' hz⟩
    obtain ⟨p,hp⟩ := above (w j b).s.countable_toSet
    obtain ⟨c,hc,hpc⟩ := big_high b.large p
    obtain ⟨z,hz',_,hgz⟩ := (hb c hc).2 (w j b).s (fun x hx => (hp x hx).trans hpc)
      (r i) ⟨i,Finset.Subset.refl _,rfl⟩
    obtain ⟨f,⟨hf,hg⟩,hbf⟩ := hr i z hz' b hgz
    let g := Function.update f j b
    have eq : g j = b := Function.update_self _ _ _
    have en (k) (hk : k ∈ S) : g k = f k := Function.update_of_ne (by rintro rfl; contradiction) _ _
    refine ⟨g,?_,?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · rwa [eq]
      · rw [en k hk]
        exact (hf k hk).1
    · intro k hk l hl ne
      rcases Finset.mem_insert.mp hk with ek|hk' <;> rcases Finset.mem_insert.mp hl with el|hl'
      · exact (ne (ek.trans el.symm)).elim
      · rw [ek,eq,en _ hl']
        exact ⟨hbf _ hl',(hf _ hl').2.2.symm⟩
      · rw [el,eq,en _ hk']
        exact (hf _ hk').2
      · rw [en _ hk',en _ hl']
        exact hg _ hk' _ hl' ne

theorem select (Y : I → Param → Prop) (w : I → Param → Pat) (G : I → Param → Finset Port)
    (h : ∀ i, often (Y i)) (hw : ∀ i a, Y i a → ∀ p ∈ (w i a).s, p ∈ a.C) :
    ∃ f : I → Param, (∀ i, Y i (f i)) ∧ ∀ i j, i ≠ j →
      compatible (f i) (f j) (w i (f i)) (G i (f i)) := by
  let _ := Fintype.ofFinite I
  choose Z s hz using fun i => thin (h i) (fun a => add (w i a) (G i a))
  have u := usual_all (fun i => restrict (big_out (s i).countable_toSet))
  obtain ⟨f,hf,hg⟩ := together Finset.univ _
    (fun i a => trim (add (w i a) (G i a)) (s i)) (fun i => (hz i).1.and u)
    (fun i => (hz i).2.2.sub (fun _ h => h.1))
  have ha (i) := hf i (Finset.mem_univ _)
  have hy (i) := (hz i).2.1 _ (ha i).1
  exact ⟨f,hy,fun i j ne => agree (hw i _ (hy i)) ((ha i).2 i) ((ha j).2 i)
    (hg j (Finset.mem_univ _) i (Finset.mem_univ _) ne.symm).1⟩

end Ports
open Ports

/- Level data. A cap bounds the guard sets and restricts the tag.
   Bit-one labels may be restricted as well. A realization copies a
   requested packet on C, controls extra ports by paint and keeps extra
   names away from the inverse image of C under the tag map. -/

namespace Build

structure Filters (X : Type) where
  nat : Ultrafilter ℕ
  tag : Ultrafilter Port
  lev : ℕ → Ultrafilter X

structure Cap (X : Type) where
  q : Set ℕ
  t : ℕ → Set Port
  k : ℕ → Set X
  tag : Set Port

variable {A : Frame X Port} {L : Filters X} {n : ℕ}

structure Fine (L : Filters X) (n : ℕ) (c : Cap X) : Prop where
  q : c.q ∈ L.nat
  t : ∀ i, c.t i ∈ L.tag
  k : ∀ i, i < n → c.k i ∈ L.lev i
  tag : c.tag ∈ L.tag

def caps {I : Type} (c : I → Cap X) : Cap X :=
  ⟨{x | ∀ i, x ∈ (c i).q},fun j => {x | ∀ i, x ∈ (c i).t j},
   fun j => {x | ∀ i, x ∈ (c i).k j},{x | ∀ i, x ∈ (c i).tag}⟩

theorem fineCaps {I : Type} [Finite I] {c : I → Cap X} (h : ∀ i, Fine L n (c i)) :
    Fine L n (caps c) :=
  ⟨(eventually_all (l := (L.nat : Filter ℕ))).mpr (fun i => (h i).q),
    fun j => (eventually_all (l := (L.tag : Filter Port))).mpr (fun i => (h i).t j),
    fun j hj => (eventually_all (l := (L.lev j : Filter X))).mpr (fun i => (h i).k j hj),
    (eventually_all (l := (L.tag : Filter Port))).mpr (fun i => (h i).tag)⟩

def allCap (X : Type) : Cap X := ⟨Set.univ,fun _ => Set.univ,fun _ => Set.univ,Set.univ⟩

theorem fineAll : Fine L n (allCap X) :=
  ⟨Filter.univ_mem (f := (L.nat : Filter ℕ)),fun _ => Filter.univ_mem (f := (L.tag : Filter Port)),
    fun i _ => Filter.univ_mem (f := (L.lev i : Filter X)),Filter.univ_mem (f := (L.tag : Filter Port))⟩

abbrev Pkt (A : Frame X Port) := Packet A Port
abbrev Info (X : Type) := Plan X Port

def valid (n : ℕ) : Role A Port → Prop
  | .blank => True
  | .inp h => {i | h i ≠ none}.Finite ∧ ∀ i x, h i = some x → A.r x ≤ n
  | .wit a _ b h => {i | h i ≠ none}.Finite ∧
      if a.lab.1 then A.r a.lab.2 < n else A.r a.lab.2 ≤ n ∧ (b = true → n = A.r a.lab.2)

def lives (C : Set Port) (i : Port) : Role A Port → Prop
  | .blank => True
  | .inp h => i ∈ C ∧ ∀ t, h t ≠ none → t ∈ C
  | .wit _ _ _ h => i ∈ C ∧ ∀ t, h t ≠ none → t ∈ C

def located (C : Set Port) (w : Pkt A) := ∀ i, lives C i (w i)

def active (w : Pkt A) (l : Lab X) : Prop :=
  ∃ i a s h, w i = .wit a s true h ∧ a.lab = l

def allows (c : Cap X) (w : Pkt A) :=
  ∀ l, active w l → if l.1 then l.2 ∈ c.k (A.r l.2) else A.v l.2 ∈ c.t (A.r l.2)

structure Legal (n : ℕ) (w : Pkt A) : Prop where
  finite : (dom w).Finite
  input : ∃ i h, w i = .inp h
  con : consistent w
  role : ∀ i, valid n (w i)

structure Fits (A : Frame X Port) (n : ℕ) (d : Info X) : Prop where
  names : ∀ x ∈ d.L, A.r x ≤ n
  before : ∀ i, ∀ x ∈ d.K i, A.r x < n
  stop : ∀ i, n ≤ i → d.K i = ∅

structure Ready (L : Filters X) (n : ℕ) (d : Info X) : Prop where
  q : d.q ∈ L.nat
  t : ∀ i, d.tags i ∈ L.tag
  k : ∀ i, i < n → d.K i ∈ L.lev i

structure Below (n : ℕ) (d : Info X) (c : Cap X) : Prop where
  q : d.q ⊆ c.q
  t : ∀ i, d.tags i ⊆ c.t i
  k : ∀ i, i < n → d.K i ⊆ c.k i

def coarse : Role A Port → ℕ
  | .wit a _ _ _ => a.layer + 1
  | _ => 0

structure Request (A : Frame X Port) where
  packet : Pkt A
  names : Finset X
  color : ℕ

structure Permitted (n : ℕ) (c : Cap X) (a : Param) (d : Request A) : Prop where
  legal : Legal n d.packet
  names : ∀ x ∈ d.names, A.r x ≤ n
  inside : located a.C d.packet
  allow : allows c d.packet
  tags : ∀ l, active d.packet l → A.v l.2 ∈ a.C

structure Realizes (a : Param) (d : Request A) (w : Pkt A) (s : Finset X) : Prop where
  exactOn : ∀ i ∈ a.C, w i = d.packet i
  paint : ∀ i ∈ dom w, i ∉ a.C → a.paint i = (coarse (w i),d.color)
  keep : d.names ⊆ s
  extra : ∀ x ∈ s, A.v x ∈ a.C → x ∈ d.names

theorem loc_mem {C} {w : Pkt A} (h : located C w) {i} (hi : i ∈ dom w) : i ∈ C := by
  have hx := h i
  cases e : w i <;> simp [e,dom,lives] at hi hx
  all_goals exact hx.1

theorem loc_sub {C E} {w : Pkt A} (h : located C w) (s : C ⊆ E) : located E w := by
  intro i
  have hx := h i
  cases e : w i <;> simp [e,lives] at hx ⊢
  all_goals exact ⟨s hx.1,fun p hp => s (hx.2 p hp)⟩

theorem list_fin {w : Pkt A} (h : (dom w).Finite) : {l | listed w l}.Finite := by
  let f : Role A Port → Option (Lab X)
    | .wit a _ _ _ => some a.lab
    | _ => none
  apply ((h.image (fun i => f (w i))).preimage (Option.some_injective _).injOn).subset
  rintro l ⟨i,b,s,e,k,hi,rfl⟩
  exact ⟨i,by simp [dom,hi],by simp [hi,f]⟩

def pattern (d : Request A) (k : ℕ) : Pat :=
  if h : (dom d.packet).Finite then
    ⟨h.toFinset,fun i => (coarse (d.packet i.val),k)⟩
  else ⟨∅,fun _ => (0,0)⟩

def named (d : Request A) : Finset Port :=
  if h : (dom d.packet).Finite then
    (d.names.image A.v) ∪ (list_fin h).toFinset.image (fun l => A.v l.2)
  else ∅

theorem pat_dom {d : Request A} (h : Legal n d.packet) (i k) :
    i ∈ (pattern d k).s ↔ i ∈ dom d.packet := by simp [pattern,h.finite]

theorem noOverlap {k : ℕ} {a b : Param} {d : Request A} {c}
    (h : Permitted n c a d) (g : compatible a b (pattern d k) (named d)) :
    (∀ i ∈ dom d.packet, i ∉ b.C ∧ b.paint i = (coarse (d.packet i),k)) ∧
    (∀ x ∈ d.names, A.v x ∉ b.C) ∧ (∀ l, listed d.packet l → A.v l.2 ∉ b.C) := by
  rcases g with ⟨g,e⟩
  refine ⟨fun i hi => ?_,fun x hx => e _ ?_,fun l hl => e _ ?_⟩
  · have hg : guesses b ⟨h.legal.finite.toFinset,fun p => (coarse (d.packet p.val),k)⟩ := by
      unfold pattern at g
      rw [dif_pos h.legal.finite] at g
      exact g
    have := hg i (h.legal.finite.mem_toFinset.mpr hi)
    exact this
  · simp only [named,dif_pos h.legal.finite]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem A.v hx)
  · simp only [named,dif_pos h.legal.finite]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
      ((list_fin h.legal.finite).mem_toFinset.mpr hl))

variable {I : Type} [Finite I]

theorem amalgamate [Nonempty I] {c : Cap X} {a : I → Param} {d : I → Request A}
    {C : Set Port} (loc : ∀ i, (a i).C ⊆ C) (h : ∀ i, Permitted n c (a i) (d i))
    (dis : ∀ i j, i ≠ j → compatible (a i) (a j) (pattern (d i) (d j).color) (named (d i))) :
    ∃ w : Pkt A, ∃ s : Finset X, Legal n w ∧ (∀ x ∈ s, A.r x ≤ n) ∧ located C w ∧
      allows c w ∧ ∀ i, Realizes (a i) (d i) w s := by
  let _ := Fintype.ofFinite I
  have cross (i j) (ne : i ≠ j) := noOverlap (h i) (dis _ _ ne)
  let occ (p) := ∃ i, p ∈ dom (d i).packet
  let w : Pkt A := fun p => if g : occ p then (d g.choose).packet p else .blank
  let s := Finset.univ.biUnion (fun i => (d i).names)
  have inside (i p) (hp : p ∈ dom (d i).packet) : p ∈ (a i).C :=
    loc_mem (h i).inside hp
  have copy (i p) (hp : p ∈ (a i).C) : w p = (d i).packet p := by
    unfold w
    split
    next g =>
      have eq : g.choose = i := by
        by_contra ne
        exact ((cross _ i ne).1 p g.choose_spec).1 hp
      rw [eq]
    next g => exact (Classical.byContradiction fun e => g ⟨i,Ne.symm e⟩)
  have src (p) (hp : p ∈ dom w) : ∃ i, p ∈ dom (d i).packet ∧ w p = (d i).packet p := by
    have g : occ p := by
      by_contra hn
      exact hp (dif_neg hn)
    exact ⟨_,g.choose_spec,dif_pos g⟩
  have wit {p b r e k} (he : w p = .wit b r e k) : ∃ i, (d i).packet p = .wit b r e k := by
    obtain ⟨i,_,hi⟩ := src p (by simp [dom,he])
    exact ⟨_,hi.symm.trans he⟩
  have cc {i j p q b f r t e g k u} (hi : (d i).packet p = .wit b r e k)
      (hj : (d j).packet q = .wit f t g u) (hl : b.lab = f.lab) (hb : e = true) : i = j := by
    subst e
    by_contra ne
    exact (cross j i (Ne.symm ne)).2.2 _ ⟨q,f,t,g,u,hj,hl.symm⟩
      ((h i).tags _ ⟨p,b,r,k,hi,rfl⟩)
  refine ⟨w,s,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · apply (Set.finite_iUnion (fun i => (h i).legal.finite)).subset
    intro p hp
    obtain ⟨i,hi,_⟩ := src p hp
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  · obtain ⟨i⟩ := (inferInstance : Nonempty I)
    obtain ⟨p,k,hp⟩ := (h i).legal.input
    exact ⟨p,k,(copy i p (inside i p (by simp [dom,hp]))).trans hp⟩
  · intro p q b f r t e g k u he hg hl
    obtain ⟨i,hi⟩ := wit he
    obtain ⟨j,hj⟩ := wit hg
    by_cases eq : i = j
    · subst j
      exact (h i).legal.con _ _ _ _ _ _ _ _ _ _ hi hj hl
    have h1 : e ≠ true := fun hh => eq (cc hi hj hl hh)
    have h2 : g ≠ true := fun hh => eq (cc (i := j) (j := i) hj hi hl.symm hh).symm
    exact (Bool.not_eq_true _ |>.mp h1).trans (Bool.not_eq_true _ |>.mp h2).symm
  · intro p
    by_cases h0 : w p = .blank
    · simp [h0,valid]
    obtain ⟨i,_,hi⟩ := src p h0
    rw [hi]
    exact (h i).legal.role p
  · intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact (h i).names _ hi
  · intro p
    by_cases h0 : w p = .blank
    · simp [h0,lives]
    obtain ⟨i,_,hi⟩ := src p h0
    rw [hi]
    exact loc_sub (h i).inside (loc i) p
  · rintro l ⟨p,b,r,k,he,hb⟩
    obtain ⟨i,hi⟩ := wit he
    exact (h i).allow l ⟨_,_,_,_,hi,hb⟩
  · intro i
    refine ⟨copy i,?_,?_,?_⟩
    · intro p hp hn
      obtain ⟨j,hj,he⟩ := src p hp
      have ne : j ≠ i := by rintro rfl; exact hn (inside _ p hj)
      rw [he]
      exact ((cross _ _ ne).1 p hj).2
    · intro x hx
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩
    · intro x hx hv
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
      by_cases ne : j = i
      · exact ne ▸ hj
      · exact ((cross _ _ ne).2.1 _ hj hv).elim

/- Build one ultrafilter directly on each level. All members must
   support every permitted finite request with arbitrary further bounds
   on the guard sets. Good allows initial restrictions on bit-one labels
   before the parameter quantifier. -/

theorem extendBasis {Y : Type} [Nonempty Y] (b : Set Y → Prop)
    (h : ∀ (J : Type) [Finite J] [Nonempty J] (f : J → Set Y),
      (∀ j, b (f j)) → ∃ x, ∀ j, x ∈ f j) :
    ∃ U : Ultrafilter Y, ∀ s, b s → s ∈ U := by
  have ne : (Filter.generate {s | b s}).NeBot := by
    apply Filter.generate_neBot_iff.mpr
    intro t ht ft
    let _ := ft.to_subtype
    by_cases e : t.Nonempty
    · let _ := e.to_subtype
      obtain ⟨x,hx⟩ := h (↥t) Subtype.val (fun i => ht i.property)
      exact ⟨x,Set.mem_sInter.mpr (fun s hs => hx ⟨s,hs⟩)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp e,Set.sInter_empty]
      exact Set.univ_nonempty
  exact ⟨Ultrafilter.of _,fun s hs => Ultrafilter.of_le (Filter.generate {s | b s})
    (Filter.mem_generate_of_mem (show s ∈ {s | b s} from hs))⟩

theorem existsTag : ∃ V : Ultrafilter Port, ∀ C, big C → C ∈ V := by
  apply extendBasis big
  intro I _ _ f h
  obtain ⟨p,_⟩ := above Set.countable_empty
  obtain ⟨q,hq,_⟩ := big_high (big_all h) p
  exact ⟨q,hq⟩

variable {p : X → Pkt A} {D : X → Info X}

def Universal (A : Frame X Port) (L : Filters X) (n : ℕ) (D : X → Info X)
    (p : X → Pkt A) :=
  ∀ w : Pkt A, Legal n w → ∀ d : Info X, Fits A n d → Ready L n d →
    ∀ v, ∃ x, A.r x = n ∧ A.v x = v ∧ D x = d ∧ p x = w

structure Bound (n : ℕ) (D : X → Info X) (p : X → Pkt A) (c : Cap X)
    (C : Set Port) (x : X) : Prop where
  lev : A.r x = n
  tag : A.v x ∈ c.tag
  later : Below n (D x) c
  pos : located C (p x)
  bits : allows c (p x)

def GoalSet (L : Filters X) (n : ℕ) (D : X → Info X) (p : X → Pkt A)
    (U : Set X) (c : Cap X) (a : Param) :=
  ∀ d, Permitted n c a d → ∀ t, Fine L n t → ∃ x ∈ U,
    A.r x = n ∧ Below n (D x) t ∧ Realizes a d (p x) (D x).L

def Good (L : Filters X) (n : ℕ) (D : X → Info X) (p : X → Pkt A) (U : Set X) :=
  ∃ c, Fine L n c ∧ usual (GoalSet L n D p U c)

structure Complete (L : Filters X) (n : ℕ) (D : X → Info X) (p : X → Pkt A)
    (U : Ultrafilter X) : Prop where
  bound : ∀ c, Fine L n c → ∀ C, big C → ∀ᶠ x in (U : Filter X), Bound n D p c C x
  good : ∀ S ∈ U, Good L n D p S

theorem findBad {U : Set X} {c : Cap X} {C} (hc : Fine L n c) (hl : big C)
    (h : ¬ Good L n D p U) :
    ∃ (Y : Param → Prop) (d : Param → Request A) (t : Param → Cap X), often Y ∧
      ∀ a, Y a → a.C ⊆ C ∧ Permitted n c a (d a) ∧ Fine L n (t a) ∧
        ∀ x ∈ U, A.r x = n → Below n (D x) (t a) → ¬ Realizes a (d a) (p x) (D x).L := by
  have no : ¬ usual (GoalSet L n D p U c) := fun g => h ⟨c,hc,g⟩
  let Y := fun a : Param => ¬ GoalSet L n D p U c a ∧ a.C ⊆ C
  have ex (a) : ∃ d : Request A, ∃ t : Cap X, Y a → a.C ⊆ C ∧ Permitted n c a d ∧ Fine L n t ∧
        ∀ x ∈ U, A.r x = n → Below n (D x) t → ¬ Realizes a d (p x) (D x).L := by
    by_cases he : Y a
    · have hb := he.1
      unfold GoalSet at hb
      push Not at hb
      obtain ⟨d,hd,t,ht,hx⟩ := hb
      exact ⟨d,t,fun _ => ⟨he.2,hd,ht,hx⟩⟩
    · exact ⟨⟨fun _ => .blank,∅,0⟩,allCap X,fun g => (he g).elim⟩
  choose d t hd using ex
  exact ⟨Y,d,t,(often_of_not no).and (restrict hl),hd⟩

/- Extra ports must have the color requested by the recipient of a
   guess. Thin to constant requested colors, then independently swap
   each recipient's color with zero. The parameter rules are invariant
   under these permutations. -/

def flipInk (k : ℕ) (z : Ink) : Ink := (z.1,Equiv.swap 0 k z.2)

@[simp] theorem flip_twice (k z) : flipInk k (flipInk k z) = z := by
  simp [flipInk]

def recolor (k : ℕ) (a : Param) : Param := {a with paint := fun p => flipInk k (a.paint p)}

@[simp] theorem recolor_twice (k a) : recolor k (recolor k a) = a := by
  simp [recolor]

def repaint (k : ℕ) (w : Pat) : Pat := ⟨w.s,fun p => flipInk k (w.value p)⟩

@[simp] theorem repaint_twice (k w) : repaint k (repaint k w) = w := by
  simp [repaint]

def retask (k : ℕ) (r : Req) : Req where
  ok w := r.ok (repaint k w)
  rich s hs := by
    obtain ⟨w,hw,h⟩ := r.rich _ hs
    exact ⟨repaint k w, by simpa using hw,h⟩

theorem permute (k) {Y} (h : often Y) : often fun a => Y (recolor k a) := by
  intro R
  let Q : Rule := ⟨R.toLaw,fun s => retask k '' R.tasks s,fun s => (R.manyTasks s).image _⟩
  obtain ⟨a,ha,hy⟩ := h Q
  refine ⟨recolor k a,?_,by simpa only [recolor_twice]⟩
  intro c hc
  obtain ⟨cl,hg⟩ := ha c hc
  refine ⟨cl,?_⟩
  intro s hs r hr
  obtain ⟨w,hw,hb,he⟩ := hg s hs (retask k r) ⟨r,hr,rfl⟩
  exact ⟨repaint k w,hw,hb,fun p hp => ⟨(he p hp).1,congrArg (flipInk k) (he p hp).2⟩⟩

theorem chooseRequests (Y : I → Param → Prop) (d : I → Param → Request A)
    (h : ∀ i, often (Y i)) {c : Cap X} (hd : ∀ i a, Y i a → Permitted n c a (d i a)) :
    ∃ a : I → Param, (∀ i, Y i (a i)) ∧ ∀ i j, i ≠ j →
      compatible (a i) (a j) (pattern (d i (a i)) (d j (a j)).color) (named (d i (a i))) := by
  have hc (i) : ∃ k, often (fun a => Y i a ∧ (d i a).color = k) :=
    often_piece (Y := fun k a => Y i a ∧ (d i a).color = k) ((h i).mono fun _ hy => ⟨_,hy,rfl⟩)
  choose k hk using hc
  let D (i) (a) := d i (recolor (k i) a)
  obtain ⟨f,hf,hg⟩ := Ports.select _ (fun i a => pattern (D i a) 0)
    (fun i a => named (D i a)) (fun i => permute (k i) (hk i)) (by
      intro i a ha p hp
      have g := hd i _ ha.1
      exact loc_mem g.inside ((pat_dom g.legal p 0).mp hp))
  refine ⟨fun i => recolor (k i) (f i), fun i => (hf i).1, ?_⟩
  intro i j ne
  rw [(hf j).2]
  have eq : pattern (D i (f i)) (k j) = repaint (k j) (pattern (D i (f i)) 0) := by
    have hh : (dom (D i (f i)).packet).Finite := (hd i _ (hf i).1).legal.finite
    unfold pattern
    rw [dif_pos hh,dif_pos hh]
    simp [repaint,flipInk]
  change compatible _ _ (pattern (D i (f i)) (k j)) _
  rw [eq]
  obtain ⟨hw,hn⟩ := hg i j ne
  exact ⟨fun p hp => ⟨(hw p hp).1,congrArg (flipInk (k j)) (hw p hp).2⟩,hn⟩

theorem meeting [Nonempty I] (earlier : ∀ i, i < n → ∀ᶠ x in (L.lev i : Filter X), A.r x = i)
    (univ : Universal A L n D p)
    (U : I → Set X) (bad : ∀ i, ¬ Good L n D p (U i))
    (c : Cap X) (hc : Fine L n c) (C) (hC : big C) :
    ∃ x, Bound n D p c C x ∧ ∀ i, x ∉ U i := by
  choose Y d t ht using fun i => findBad hc hC (bad i)
  obtain ⟨a,ha,dis⟩ := chooseRequests Y d (fun i => (ht i).1)
    (fun i z hy => ((ht i).2 z hy).2.1)
  have hy (i) := (ht i).2 _ (ha i)
  obtain ⟨w,s,hw,hs,hpos,hallow,hreal⟩ :=
    amalgamate (fun i => (hy i).1) (fun i => (hy i).2.1) dis
  let b := caps (fun i => t i (a i))
  have hb : Fine L n b := fineCaps (fun i => (hy i).2.2.1)
  let e : Info X := ⟨c.q ∩ b.q,fun i => c.t i ∩ b.t i,
    fun i => if i < n then c.k i ∩ b.k i ∩ {x | A.r x = i} else ∅,s⟩
  have fit : Fits A n e := by
    refine ⟨hs,?_,fun i hi => if_neg (not_lt.mpr hi)⟩
    intro i x h
    change x ∈ (if i < n then c.k i ∩ b.k i ∩ {x | A.r x = i} else (∅ : Set X)) at h
    split at h
    next hi => exact (show A.r x = i from h.2).trans_lt hi
    next => exact h.elim
  have ready : Ready L n e := by
    refine ⟨inter_mem (f := (L.nat : Filter ℕ)) hc.q hb.q,
      fun i => inter_mem (f := (L.tag : Filter Port)) (hc.t i) (hb.t i),?_⟩
    intro i hi
    simp only [e,if_pos hi]
    exact inter_mem (f := (L.lev i : Filter X)) (inter_mem (hc.k i hi) (hb.k i hi)) (earlier i hi)
  obtain ⟨v,hv⟩ := Filter.nonempty_of_mem (f := (L.tag : Filter Port)) hc.tag
  obtain ⟨x,hx,htg,hd,hp⟩ := univ w hw e fit ready v
  refine ⟨x,⟨hx,htg.symm ▸ hv,?_,hp.symm ▸ hpos,hp.symm ▸ hallow⟩,?_⟩
  · rw [hd]
    refine ⟨Set.inter_subset_left,fun i => Set.inter_subset_left,?_⟩
    intro i hi y hy
    simp only [e,if_pos hi] at hy
    exact hy.1.1
  · intro i h
    apply (hy i).2.2.2 x h hx
    · rw [hd]
      refine ⟨fun y hy => hy.2 i, fun j y hy => hy.2 i, ?_⟩
      intro j hj y hy
      simp only [e,if_pos hj] at hy
      exact hy.1.2 i
    · rw [hp,hd]
      exact hreal i

theorem bigFull : big Set.univ :=
  ⟨⟨fun _ => ∅,fun _ => Set.countable_empty⟩,fun _ _ => trivial⟩

theorem basic (a : Param) (c : Cap X) (n) : ∃ d : Request A, Permitted n c a d := by
  obtain ⟨i,hi⟩ := topMem a
  let w : Pkt A := fun j => if j = i then .inp (fun _ => none) else .blank
  have no (j) (b : Mark A) (s e k) : w j ≠ .wit b s e k := by unfold w; split <;> simp
  refine ⟨⟨w,∅,0⟩,⟨⟨?_,⟨i,_,if_pos rfl⟩,?_,?_⟩,by simp,?_,?_,?_⟩⟩
  · have eq : dom w = {i} := by ext j; simp [dom,w]
    rw [show (⟨w,∅,0⟩ : Request A).packet = w from rfl,eq]
    exact Set.finite_singleton _
  · intro j m b f s t e g r k he
    exact (no _ _ _ _ _ he).elim
  · intro j
    change valid n (w j)
    unfold w
    split <;> simp [valid]
  · intro j
    change lives a.C j (w j)
    unfold w
    split
    next h => simp [lives,h,hi]
    next => trivial
  · rintro l ⟨j,b,s,k,h,_⟩
    exact (no _ _ _ _ _ h).elim
  · rintro l ⟨j,b,s,k,h,_⟩
    exact (no _ _ _ _ _ h).elim

theorem emptyBad : ¬ Good L n D p ∅ := by
  rintro ⟨c,hc,g⟩
  obtain ⟨a,ha⟩ := g.some
  obtain ⟨d,hd⟩ := basic (A := A) a c n
  obtain ⟨_,h,_⟩ := ha _ hd _ hc
  exact h.elim

theorem existsComplete [Nonempty X]
    (earlier : ∀ i, i < n → ∀ᶠ x in (L.lev i : Filter X), A.r x = i)
    (univ : Universal A L n D p) :
    ∃ U, Complete L n D p U := by
  let b (s : Set X) := ∃ c C E, Fine L n c ∧ big C ∧ ¬ Good L n D p E ∧
    s = {x | Bound n D p c C x ∧ x ∉ E}
  have hb (J : Type) [Finite J] [Nonempty J] (f : J → Set X) (h : ∀ j, b (f j)) :
      ∃ x, ∀ j, x ∈ f j := by
    unfold b at h
    choose c C E hc using h
    obtain ⟨x,hx,he⟩ := meeting earlier univ E (fun j => (hc j).2.2.1) (caps c)
      (fineCaps fun j => (hc j).1) _ (big_all (C := C) fun j => (hc j).2.1)
    refine ⟨x,fun j => ?_⟩
    rw [(hc j).2.2.2]
    refine ⟨⟨hx.lev,hx.tag j,⟨fun y hy => hx.later.q hy j,fun i y hy => hx.later.t i hy j,
      fun i hi y hy => hx.later.k i hi hy j⟩,loc_sub hx.pos (fun _ h => h j),?_⟩,he j⟩
    intro l hl
    have h' := hx.bits l hl
    split at h' <;> split <;> first | contradiction | exact h' j
  obtain ⟨U,hU⟩ := extendBasis b hb
  refine ⟨U,⟨?_,?_⟩⟩
  · intro c hc C hC
    have hmem := hU _ ⟨c,C,∅,hc,hC,emptyBad,rfl⟩
    exact Filter.mem_of_superset (f := (U : Filter X)) hmem (fun x hx => hx.1)
  · intro S hs
    by_contra bad
    have hmem := hU _ ⟨_,_,_,fineAll,bigFull,bad,rfl⟩
    obtain ⟨x,hx,hy⟩ := Filter.nonempty_of_mem (f := (U : Filter X)) (inter_mem hmem hs)
    exact hx.2 hy

/- At stage n only the earlier level ultrafilters matter. Use well
   founded recursion and assemble the decoders by taking their values
   on their own levels. -/

structure Rows (A : Frame X Port) (L : Filters X) (D : X → Info X) (p : X → Pkt A) : Prop where
  law : ∀ x, Legal (A.r x) (p x)
  fits : ∀ x, Fits A (A.r x) (D x)
  ready : ∀ x, Ready L (A.r x) (D x)
  full : ∀ n, Universal A L n D p
  comp : ∀ n, Complete L n D p (L.lev n)
  tails : ∀ n, {i | n ≤ i} ∈ L.nat
  clubs : ∀ C, big C → C ∈ L.tag

theorem Complete.level {U} (h : Complete L n D p U) :
    ∀ᶠ x in (U : Filter X), A.r x = n :=
  (h.bound _ fineAll _ bigFull).mono fun _ hx => hx.lev

structure Slice (A : Frame X Port) where
  D : X → Info X
  p : X → Pkt A
  U : Ultrafilter X

structure Row (A : Frame X Port) (L : Filters X) (n : ℕ) (s : Slice A) : Prop where
  law : ∀ x, A.r x = n → Legal n (s.p x)
  fits : ∀ x, A.r x = n → Fits A n (s.D x)
  ready : ∀ x, A.r x = n → Ready L n (s.D x)
  full : Universal A L n s.D s.p
  comp : Complete L n s.D s.p s.U

def Enough (A : Frame X Port) :=
  ∀ (n : ℕ) (L : Filters X), (∀ i, i < n → ∀ᶠ x in ((L : Filters X).lev i : Filter X), A.r x = i) →
    ∃ s, Row A L n s

theorem recSeq {Y : Type} [Nonempty Y] (R : ℕ → (ℕ → Y) → Y → Prop)
    (ok : ℕ → Y → Prop) (step : ∀ n (f : ℕ → Y), (∀ i, i < n → ok i (f i)) → ∃ y, R n f y ∧ ok n y)
    (stable : ∀ n (f g : ℕ → Y) y, (∀ i, i < n → f i = g i) → R n f y → R n g y) :
    ∃ f, ∀ n, R n f (f n) ∧ ok n (f n) := by
  let ext (n) (g : ∀ i, i < n → {y // ok i y}) (i : ℕ) : Y :=
    if h : i < n then (g i h).val else Classical.ofNonempty
  have make (n) (g : ∀ i, i < n → {y // ok i y}) : ∃ y : {y // ok n y}, R n (ext n g) y.val := by
    obtain ⟨y,hy,ho⟩ := step n (ext n g) (by
      intro i hi
      unfold ext
      rw [dif_pos hi]
      exact (g i hi).property)
    exact ⟨⟨y,ho⟩,hy⟩
  let u := Nat.lt_wfRel.wf.fix (C := fun n => {y // ok n y}) (fun n g => (make n g).choose)
  refine ⟨fun i => (u i).val,fun n => ⟨?_,(u n).property⟩⟩
  have hu : u n = (make n (fun i _ => u i)).choose :=
    Nat.lt_wfRel.wf.fix_eq (C := fun n => {y // ok n y}) (fun n g => (make n g).choose) n
  have hh := (make n (fun i _ => u i)).choose_spec
  rw [← hu] at hh
  exact stable n _ _ _ (fun i hi => dif_pos hi) hh

theorem changeRow {M : Filters X} {s t : Slice A} (h : Row A L n s)
    (nat : L.nat = M.nat) (tg : L.tag = M.tag)
    (lv : ∀ i, i < n → L.lev i = M.lev i) (un : s.U = t.U)
    (eq : ∀ x, A.r x = n → s.D x = t.D x ∧ s.p x = t.p x) :
    Row A M n t := by
  have fine (c) : Fine L n c ↔ Fine M n c := by
    constructor
    · intro g
      exact ⟨nat ▸ g.q,fun i => tg ▸ g.t i,fun i hi => lv i hi ▸ g.k i hi,tg ▸ g.tag⟩
    · intro g
      exact ⟨nat.symm ▸ g.q,fun i => tg.symm ▸ g.t i,
        fun i hi => (lv i hi).symm ▸ g.k i hi,tg.symm ▸ g.tag⟩
  have ready (e) : Ready L n e ↔ Ready M n e := by
    constructor
    · intro g
      exact ⟨nat ▸ g.q,fun i => tg ▸ g.t i,fun i hi => lv i hi ▸ g.k i hi⟩
    · intro g
      exact ⟨nat.symm ▸ g.q,fun i => tg.symm ▸ g.t i,fun i hi => (lv i hi).symm ▸ g.k i hi⟩
  refine ⟨fun x hx => (eq x hx).2 ▸ h.law x hx,fun x hx => (eq x hx).1 ▸ h.fits x hx,
    fun x hx => (eq x hx).1 ▸ (ready _).mp (h.ready x hx),?_,?_⟩
  · intro w hw e he hr v
    obtain ⟨x,hx,hv,hd,hp⟩ := h.full w hw e he ((ready _).mpr hr) v
    exact ⟨x,hx,hv,(eq x hx).1.symm.trans hd,(eq x hx).2.symm.trans hp⟩
  · rw [← un]
    constructor
    · intro c hc C hC
      apply (h.comp.bound c ((fine c).mpr hc) C hC).mono
      intro x hx
      have ee := eq x hx.lev
      exact ⟨hx.lev,hx.tag,ee.1 ▸ hx.later,ee.2 ▸ hx.pos,ee.2 ▸ hx.bits⟩
    · intro U hU
      obtain ⟨c,hc,hg⟩ := h.comp.good _ hU
      refine ⟨c,(fine _).mp hc,hg.mono ?_⟩
      intro a ha d hd u hu
      obtain ⟨x,hx,hn,hb,hr⟩ := ha _ hd _ ((fine u).mpr hu)
      exact ⟨x,hx,hn,(eq x hn).1 ▸ hb,by rw [← (eq x hn).1,← (eq x hn).2]; exact hr⟩

theorem rowsExist [Nonempty X] (h : Enough A) : ∃ L D p, Rows A L D p := by
  obtain ⟨V,hV⟩ := existsTag
  let F := Ultrafilter.of (atTop : Filter ℕ)
  let pred := fun (f : ℕ → Slice A) => (⟨F,V,fun i => (f i).U⟩ : Filters X)
  let _ : Nonempty (Slice A) := ⟨⟨fun _ => ⟨∅,fun _ => ∅,fun _ => ∅,∅⟩,
    fun _ _ => .blank,pure Classical.ofNonempty⟩⟩
  obtain ⟨f,hf⟩ := recSeq (fun n g s => Row A (pred g) n s)
    (fun n s => ∀ᶠ x in (s.U : Filter X), A.r x = n) (by
      intro n g hg
      obtain ⟨s,hs⟩ := h n (pred g) hg
      exact ⟨s,hs,hs.comp.level⟩) (by
      intro n g k y eq u
      exact changeRow u rfl rfl (fun i hi => congrArg Slice.U (eq i hi)) rfl (fun _ _ => ⟨rfl,rfl⟩))
  let D (x) := (f (A.r x)).D x
  let p (x) := (f (A.r x)).p x
  have hr (n) : Row A (pred f) n ⟨D,p,(f n).U⟩ :=
    changeRow (hf n).1 rfl rfl (fun _ _ => rfl) rfl (by intro x e; subst n; exact ⟨rfl,rfl⟩)
  exact ⟨pred f,D,p,fun x => (hr _).law x rfl,fun x => (hr _).fits x rfl,
    fun x => (hr _).ready x rfl,fun n => (hr n).full,fun n => (hr n).comp,
    fun n => Ultrafilter.of_le (atTop : Filter ℕ) (Ici_mem_atTop n),hV⟩

theorem firstPlan (h : Rows A L D p) (n) :
    ∃ e, Fits A n e ∧ Ready L n e := by
  obtain ⟨x,hx⟩ := (h.comp n).level.exists
  exact ⟨D x,hx ▸ h.fits x,hx ▸ h.ready x⟩

theorem package (h : Rows A L D p) {n} {w : Pkt A} (hw : Legal n w) :
    ∃ z, A.r z = n ∧ p z = w := by
  obtain ⟨e,he,hr⟩ := firstPlan h n
  obtain ⟨i,_⟩ := above Set.countable_empty
  obtain ⟨z,hz,_,_,hp⟩ := h.full n w hw e he hr i
  exact ⟨_,hz,hp⟩

def sleeping (i : IHst X Port) : WHst Port :=
  fun t => if i t = none then none else some none

theorem sleeping_ok {i : IHst X Port} (hi : {t | i t ≠ none}.Finite) :
    {t | sleeping i t ≠ none}.Finite := by simpa [sleeping] using hi

theorem check_sleep (x z : X) (i : IHst X Port) (a : Mark A) (s b) :
    check A D x z i a s b (sleeping i) ↔ current A D a.lab s b (A.r z) x := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro t ht y e n _ he
  have eq : sleeping i t = some none := by
    unfold sleeping
    split
    next hi => simp [sleeping,hi] at ht
    next => rfl
  rcases he with ⟨_,he⟩|⟨q,hq,eq',he⟩
  · rw [he t le_rfl] at eq
    contradiction
  · rcases hq.eq_or_lt with rfl|hl
    · rw [eq] at eq'
      cases eq'
    · rw [he t hl le_rfl] at eq
      contradiction

/- Realize each representative with two witness ports and a fresh
   input port for its layer. At old changes of either input on its
   respective port the witness is inactive. -/

theorem trio {i j k : Port} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (a : Mark A) (u v : IHst X Port)
    (hu : {t | u t ≠ none}.Finite) (hv : {t | v t ≠ none}.Finite)
    (n : ℕ) (rank : n = if a.lab.1 then A.r a.lab.2 + 1 else A.r a.lab.2) :
    ∃ w : Pkt A, Legal n w ∧ dom w = {i,j,k} ∧ w i = .wit a false true (sleeping u) ∧
      w j = .wit a true true (sleeping v) := by
  let w : Pkt A := fun l => if l = i then .wit a false true (sleeping u)
    else if l = j then .wit a true true (sleeping v)
    else if l = k then .inp (fun _ => none) else .blank
  have eq : dom w = {i,j,k} := by
    ext l
    simp [w,dom]
    split_ifs <;> simp_all
  have bit {l b s e r} (h : w l = .wit b s e r) : e = true := by
    unfold w at h
    split_ifs at h <;> cases h <;> rfl
  refine ⟨w,⟨by rw [eq]; simp,⟨k,fun _ => none,by simp [w,hki,hkj]⟩,
    fun _ _ _ _ _ _ _ _ _ _ hx hy _ => (bit hx).trans (bit hy).symm,?_⟩,
    eq,by simp [w],by simp [w,hij.symm]⟩
  intro l
  have rank' : if a.lab.1 then A.r a.lab.2 < n else A.r a.lab.2 ≤ n ∧ (true = true → n = A.r a.lab.2) := by
    rw [rank]; split <;> simp
  unfold w
  split_ifs
  · exact ⟨sleeping_ok hu,rank'⟩
  · exact ⟨sleeping_ok hv,rank'⟩
  · simp [valid]
  · trivial

theorem linkOnly {u z : X} {i : Port}
    (both : i ∈ dom (p u) ∧ i ∈ dom (p z))
    (only : ∀ l ∈ dom (p u), l ∈ dom (p z) → l = i) :
    relation D p u z ↔ localRel D u z (p u i) (p z i) := by
  refine ⟨fun h => h.2 _ both.1 both.2, fun h => ⟨⟨i,both⟩,?_⟩⟩
  intro l a b
  rwa [only l a b]

set_option maxHeartbeats 800000 in
theorem makeArray (h : Rows A L D p) (u x : X) (b : Bool)
    (dis : Disjoint (dom (p u)) (dom (p x))) (bound : b = true → A.r x < A.r u) :
    array A (relation D p) (b,x) u x := by
  obtain ⟨i,hi,ei⟩ := (h.law u).input
  obtain ⟨j,hj,ej⟩ := (h.law x).input
  have fi : {t | hi t ≠ none}.Finite := by
    have e := (h.law u).role i
    rw [ei] at e
    exact e.1
  have fj : {t | hj t ≠ none}.Finite := by
    have e := (h.law x).role j
    rw [ej] at e
    exact e.1
  have mi : i ∈ dom (p u) := by simp [dom,ei]
  have mj : j ∈ dom (p x) := by simp [dom,ej]
  have ni := Set.disjoint_left.mp dis mi
  have nj := Set.disjoint_left.mp dis.symm mj
  have ne : i ≠ j := by rintro rfl; contradiction
  let U := dom (p u) ∪ dom (p x)
  have hu : U.Finite := (h.law u).finite.union (h.law x).finite
  have : Infinite ↥(Uᶜ : Set Port) := hu.infinite_compl.to_subtype
  let g := Infinite.natEmbedding ↥(Uᶜ : Set Port)
  let k := fun n => (g n).val
  have fresh (n) : k n ∉ U := (g n).property
  have inj : Function.Injective k := Subtype.val_injective.comp g.injective
  let r := if b then A.r x+1 else A.r x
  let a (n) (v : Ix A (b,x)) : Mark A := ⟨(b,x),n,v⟩
  have ex (n v) : ∃ z, A.r z = r ∧ dom (p z) = {i,j,k n} ∧
      p z i = .wit (a n v) false true (sleeping hi) ∧
      p z j = .wit (a n v) true true (sleeping hj) := by
    have ki : k n ≠ i := fun e => fresh n (Or.inl (e.symm ▸ mi))
    have kj : k n ≠ j := fun e => fresh n (Or.inr (e.symm ▸ mj))
    obtain ⟨w,hw,he⟩ := trio ne ki kj (a n v) hi hj fi fj r rfl
    obtain ⟨z,hz,hp⟩ := package h hw
    exact ⟨z,hz,hp.symm ▸ he⟩
  choose z hz using ex
  have inside (n v) : i ∈ dom (p (z n v)) := by simp [(hz n v).2.1]
  have inside' (n v) : j ∈ dom (p (z n v)) := by simp [(hz n v).2.1]
  have layer (n m) (v w) (h0 : n ≠ m) (win : (a n v).wins (a m w)) :
      relation D p (z n v) (z m w) := by
    refine ⟨⟨i,inside _ _,inside _ _⟩,?_⟩
    intro l hl hm
    simp only [(hz _ _).2.1,Set.mem_insert_iff,Set.mem_singleton_iff] at hl hm
    have : l = i ∨ l = j := by
      rcases hl with e|e|e
      · exact Or.inl e
      · exact Or.inr e
      rcases hm with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      exact (h0 (inj (e.symm.trans h))).elim
    rcases this with rfl|rfl
    · rw [(hz _ _).2.2.1,(hz _ _).2.2.1]
      exact win
    · rw [(hz _ _).2.2.2,(hz _ _).2.2.2]
      exact win
  refine ⟨z,?_,?_⟩
  · intro n v
    have only (l) (hu : l ∈ dom (p u)) (h' : l ∈ dom (p (z n v))) : l = i := by
      simp [(hz n v).2.1] at h'
      rcases h' with e|rfl|rfl
      · exact e
      · contradiction
      · exact (fresh n (Or.inl hu)).elim
    have only' (l) (hx : l ∈ dom (p x)) (h' : l ∈ dom (p (z n v))) : l = j := by
      simp [(hz n v).2.1] at h'
      rcases h' with rfl|e|rfl
      · contradiction
      · exact e
      · exact (fresh n (Or.inr hx)).elim
    rw [linkOnly ⟨mi,inside _ _⟩ only,
      linkOnly ⟨inside _ _,mi⟩ (fun l hl hu => only l hu hl),
      linkOnly ⟨mj,inside' _ _⟩ only',
      linkOnly ⟨inside' _ _,mj⟩ (fun l hl hu => only' l hu hl),
      ei,ej,(hz _ _).2.2.1,(hz _ _).2.2.2]
    cases b <;> simp [localRel,check_sleep,current,a,(hz _ _).1,r] at bound ⊢
    all_goals omega
  · intro n m e v w
    split
    next h0 => exact layer _ _ _ _ e.ne ⟨rfl, Or.inl ⟨e, by simpa [a] using h0⟩⟩
    next h0 => exact layer _ _ _ _ e.ne' ⟨rfl, Or.inr ⟨e, by simpa [a] using h0⟩⟩

theorem control (h : Rows A L D p) : Control A D p L.nat L.tag L.lev := by
  refine ⟨fun x => (h.law x).finite,fun x => (h.law x).con,
    fun x => (h.ready x).q,fun x => (h.ready x).t,fun x => (h.ready x).k,
    fun i => (h.comp i).level,?_,?_,?_,makeArray h⟩
  · intro i s hs
    have hf : Fine L i {allCap X with tag := s} :=
      ⟨(fineAll (L := L) (n := i)).q,(fineAll (L := L) (n := i)).t,(fineAll (L := L) (n := i)).k,hs⟩
    exact ((h.comp i).bound _ hf _ bigFull).mono fun _ hx => hx.tag
  · intro i y
    have g := big_out (h.law y).finite.countable
    apply ((h.comp i).bound _ fineAll _ g).mono
    exact fun x hx => Set.disjoint_left.mpr fun _ hy hp => loc_mem hx.pos hp hy
  · intro i y b
    let s := (fun l : Lab X => A.v l.2) '' {l | listed (p y) l}
    have hs : s.Finite := (list_fin (h.law y).finite).image _
    have hf : Fine L i {allCap X with tag := sᶜ} :=
      ⟨(fineAll (L := L) (n := i)).q,(fineAll (L := L) (n := i)).t,
        (fineAll (L := L) (n := i)).k,h.clubs _ (big_out hs.countable)⟩
    exact ((h.comp i).bound _ hf _ bigFull).mono fun x hx hh => hx.tag ⟨(b,x),hh,rfl⟩

theorem coarseDiff {x y} {u v : Role A Port} (h : localRel D x y u v) :
    coarse u ≠ coarse v := by
  cases u <;> cases v <;> simp [localRel,coarse] at *
  exact Mark.diff h

theorem coloring (h : Rows A L D p) : ∃ χ : X → ℕ,
    ∀ x y, relation D p x y → χ x ≠ χ y := by
  have le : Cardinal.mk Port ≤ Cardinal.mk (Set ℕ) := by
    rw [Ports.sizePort,Cardinal.aleph_one_le_iff,Cardinal.mk_set,Cardinal.mk_nat]
    exact Cardinal.cantor _
  obtain ⟨e⟩ := (show Nonempty (Port ↪ Set ℕ) from le)
  have diff (i j : Port) : ∃ n, (n ∈ e i ↔ n ∈ e j) → i = j := by
    by_contra! hn
    exact (hn 0).2 (e.injective (Set.ext fun n => (hn n).1))
  choose atBit hbit using diff
  let doms (x) := (h.law x).finite.toFinset
  let key (x) := (doms x).biUnion fun i => (doms x).image (atBit i)
  let mask (s : Finset ℕ) (i : Port) := s.filter (· ∈ e i)
  let table (x) := (doms x).image fun i => (mask (key x) i,coarse (p x i))
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat (Finset ℕ × Finset (Finset ℕ × ℕ))
  refine ⟨fun x => g (key x,table x),?_⟩
  intro x y r hc
  obtain ⟨i,hx,hy⟩ := r.1
  obtain ⟨hk,ht⟩ := Prod.mk.inj (hg hc)
  have hi : i ∈ doms x := (h.law x).finite.mem_toFinset.mpr hx
  have hi' : i ∈ doms y := (h.law y).finite.mem_toFinset.mpr hy
  have ht' : (mask (key x) i,coarse (p x i)) ∈ table y :=
    ht ▸ (show (mask (key x) i,coarse (p x i)) ∈ table x from Finset.mem_image_of_mem _ hi)
  obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp ht'
  rw [hk] at hij
  obtain ⟨he,hd⟩ := Prod.mk.inj hij
  have ha : atBit j i ∈ key y :=
    Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image_of_mem _ hi'⟩
  have eq := hbit j i (by
    have hh := Finset.ext_iff.mp he (atBit j i)
    simpa [mask,ha] using hh)
  subst j
  exact coarseDiff (r.2 i hx hy) hd.symm

/- Map each rank to the least retained rank at least as large.
   Choose one parameter for all retained ranks. The common restrictions
   on guards of rank j use only earlier allowances through j. -/

structure Options (L : Filters X) (D : X → Info X) (p : X → Pkt A) (U : Set X) where
  S : Set ℕ
  high : S ∈ L.nat
  live : ∀ i ∈ S, U ∈ L.lev i
  ρ : ℕ → ℕ
  up : ∀ i, i ≤ ρ i
  land : ∀ i, ρ i ∈ S
  mono : Monotone ρ
  stay : ∀ i ∈ S, ρ i = i
  a : Param
  sh : Shift a
  c : ℕ → Cap X
  fine : ∀ i, Fine L i (c i)
  fill : ∀ i ∈ S, GoalSet L i D p U (c i) a
  χ : X → ℕ
  col : ∀ x y, relation D p x y → χ x ≠ χ y

variable {U : Set X}

theorem options (h : Rows A L D p) (hU : U ∈ stack L.nat L.lev) :
    Nonempty (Options L D p U) := by
  let S := {i | U ∈ L.lev i}
  have high : S ∈ L.nat := hU
  have up (n) : ∃ j, n ≤ j ∧ j ∈ S :=
    Filter.nonempty_of_mem (f := (L.nat : Filter ℕ)) (inter_mem (h.tails n) high)
  let r n := Nat.find (up n)
  have hr n : n ≤ r n ∧ r n ∈ S := Nat.find_spec (up n)
  have get (i) : ∃ c, Fine L i c ∧ usual (fun a => i ∈ S → GoalSet L i D p U c a) := by
    by_cases hi : i ∈ S
    · obtain ⟨c,hc,hg⟩ := (h.comp i).good _ hi
      exact ⟨_,hc,hg.mono (fun _ h _ => h)⟩
    · exact ⟨_,fineAll,usual_true.mono (fun _ _ he => (hi he).elim)⟩
  choose c hc using get
  obtain ⟨a,ha⟩ := (usual_all (fun i => (hc i).2)).some
  obtain ⟨s⟩ := shift a
  obtain ⟨χ,hχ⟩ := coloring h
  exact ⟨⟨S,high,fun _ hi => hi,r,fun i => (hr i).1,fun i => (hr i).2,
    fun i j hij => Nat.find_min' (up i) ⟨hij.trans (hr j).1,(hr j).2⟩,
    fun i hi => le_antisymm (Nat.find_min' (up i) ⟨le_rfl,hi⟩) (hr i).1,
    a,s,c,fun i => (hc i).1,ha,χ,hχ⟩⟩

namespace Options

variable (o : Options L D p U)

def tagSet (i : ℕ) := o.a.C ∩ (o.c i).t i

def common (H : ℕ → Set X) (j : ℕ) : Cap X where
  q := o.S
  t := o.tagSet
  k i := (if i < j then H i else Set.univ) ∩ {x | ∀ m : Fin (j+1), i < m.val → x ∈ (o.c m.val).k i}
  tag := o.a.C

theorem fineCommon (h : Rows A L D p) {j : ℕ} {H : ℕ → Set X} (hh : ∀ i, i < j → H i ∈ L.lev i) :
    Fine L j (o.common H j) := by
  have ht := h.clubs _ o.a.large
  refine ⟨o.high,fun i => inter_mem (f := (L.tag : Filter Port)) ht ((o.fine i).t i),?_,ht⟩
  intro i hi
  simp only [common,if_pos hi]
  apply inter_mem (f := (L.lev i : Filter X)) (hh i hi)
  change ∀ᶠ x in (L.lev i : Filter X), ∀ m : Fin (j+1), i < m.val → x ∈ (o.c m.val).k i
  apply eventually_all.mpr
  intro m
  by_cases hm : i < m.val
  · exact ((eventually_mem_set (l := (L.lev i : Filter X)) (s := (o.c m.val).k i)).mpr
      ((o.fine m.val).k i hm)).mono fun _ h _ => h
  · exact Eventually.of_forall fun _ he => (hm he).elim

def lock (H : ℕ → Set X) (i : ℕ) (x : X) : Prop :=
  A.r x = i ∧ A.v x ∈ o.a.C ∧ (i ∈ o.S →
    x ∈ U ∧ Bound i D p (o.common H i) {p | o.sh.g p = p} x)

structure Holds (H : ℕ → Set X) : Prop where
  large : ∀ i, H i ∈ L.lev i
  rules : ∀ i, ∀ x ∈ H i, o.lock H i x

theorem locks (h : Rows A L D p) : ∃ H, o.Holds H := by
  have ex (i : ℕ) (H : ℕ → Set X) (hh : ∀ m, m < i → H m ∈ L.lev m) :
      ∃ Y : Set X, (∀ x ∈ Y, o.lock H i x) ∧ Y ∈ L.lev i := by
    have hz := (h.comp i).bound _ (o.fineCommon h hh) _ o.sh.fix
    refine ⟨{x | o.lock H i x},fun _ h => h,?_⟩
    have aux : ∀ᶠ x in (L.lev i : Filter X), i ∈ o.S → x ∈ U := by
      by_cases hi : i ∈ o.S
      · have hu : U ∈ L.lev i := o.live i hi
        exact ((eventually_mem_set (l := (L.lev i : Filter X))).mpr hu).mono fun _ hx _ => hx
      · exact Eventually.of_forall fun _ he => (hi he).elim
    change ∀ᶠ x in (L.lev i : Filter X), o.lock H i x
    filter_upwards [hz,aux] with x hx he using ⟨hx.lev,hx.tag,fun hi => ⟨he hi,hx⟩⟩
  obtain ⟨H,hH⟩ := recSeq (fun i H Y => ∀ x ∈ Y, o.lock H i x) (fun i Y => Y ∈ L.lev i)
    ex (by
      intro n f g y eq hf x hx
      have he : o.common f n = o.common g n := by
        have e : (fun i => if i < n then f i else Set.univ) =
            (fun i => if i < n then g i else Set.univ) := by
          funext i
          by_cases hi : i < n
          · simp [hi,eq i hi]
          · simp [hi]
        have ee (i) : (if i < n then f i else Set.univ) = (if i < n then g i else Set.univ) :=
          congrFun e i
        simp only [common,ee]
      simpa [lock,he] using hf x hx)
  exact ⟨H,fun i => (hH i).2,fun i => (hH i).1⟩

/- Move the old histories to shifted times, recording the old initial
   values at d for moved vertices. At stationary vertices this record is
   implicit. The new current bit may drop a requirement from the data
   side when the guard side can take it over. -/

variable (H : ℕ → Set X)

def still (z : X) := A.r z ∈ o.S ∧ z ∈ H (A.r z)

def keep (z : X) (l : Lab X) : Prop :=
  if l.1 then l.2 ∈ H (A.r l.2) ∧ l.2 ∈ (o.c (o.ρ (A.r z))).k (A.r l.2)
  else A.r l.2 ∈ o.S ∧ A.v l.2 ∈ o.tagSet (A.r l.2)

def newBit (z : X) (l : Lab X) (b : Bool) := if o.keep H z l then b else false

def send {Y : Type} (h : Port → Y) (v : Y) (i : Port) :=
  if e : ∃ j, o.sh.g j = i then h e.choose else v

theorem sent {Y : Type} (h : Port → Y) (v : Y) (i) : o.send h v (o.sh.g i) = h i := by
  have e : ∃ j, o.sh.g j = o.sh.g i := ⟨i,rfl⟩
  unfold send
  rw [dif_pos e,o.sh.g.injective e.choose_spec]

theorem missing {Y : Type} (h : Port → Y) (v : Y) {i} (hi : ¬∃ j, o.sh.g j = i) :
    o.send h v i = v := dif_neg hi

theorem finiteSend {Y : Type} {h : Port → Y} {v : Y} (hf : {i | h i ≠ v}.Finite) :
    {i | o.send h v i ≠ v}.Finite := by
  apply (hf.image o.sh.g).subset
  intro j hj
  by_cases he : ∃ i, o.sh.g i = j
  · obtain ⟨i,rfl⟩ := he
    exact ⟨i,fun e => hj ((o.sent h v i).trans e),rfl⟩
  · exact (hj (o.missing _ _ he)).elim

def record {Y : Type} (z : X) (v : Y) (h : Port → Option Y) (i) :=
  if i = o.sh.d ∧ ¬ o.still H z then some v else o.send h none i

theorem shifted {Y : Type} (z : X) (v : Y) (h : Port → Option Y) (i) :
    o.record H z v h (o.sh.g i) = h i := by
  rw [record,if_neg (fun he => o.sh.miss i he.1),sent]

theorem atD {Y : Type} (z : X) (v : Y) (h : Port → Option Y) :
    o.record H z v h o.sh.d = if o.still H z then none else some v := by
  have hn : ¬ ∃ j, o.sh.g j = o.sh.d := fun ⟨j,hj⟩ => o.sh.miss _ hj
  simp [record,o.missing h none hn]

theorem absent {Y : Type} (z : X) (v : Y) (h : Port → Option Y) {i}
    (hi : ¬∃ j, o.sh.g j = i) (hd : i ≠ o.sh.d) : o.record H z v h i = none := by
  rw [record,if_neg (fun he => hd he.1),o.missing _ _ hi]

theorem recordFinite {Y : Type} (z : X) (v : Y) {h : Port → Option Y} (hf : {i | h i ≠ none}.Finite) :
    {i | o.record H z v h i ≠ none}.Finite := by
  apply ((o.finiteSend hf).insert o.sh.d).subset
  intro i hi
  by_cases hd : i = o.sh.d
  · exact Or.inl hd
  · exact Or.inr fun e => hi (by simp [record,hd,e])

theorem recordIn {Y : Type} (z : X) (v : Y) (h : Port → Option Y) (i) :
    o.record H z v h i ≠ none → i ∈ o.a.C := by
  intro hi
  by_cases hd : i = o.sh.d
  · exact hd.symm ▸ o.sh.hd
  by_cases he : ∃ j, o.sh.g j = i
  · obtain ⟨j,rfl⟩ := he
    exact o.sh.gd j
  · exact (hi (o.absent _ _ _ _ he hd)).elim

theorem recordSame {Y : Type} {z : X} (hz : o.still H z) (v : Y) (h : Port → Option Y)
    (hh : ∀ i, h i ≠ none → o.sh.g i = i) : o.record H z v h = h := by
  funext i
  by_cases hi : h i = none
  · by_cases he : ∃ j, o.sh.g j = i
    · obtain ⟨j,rfl⟩ := he
      rw [shifted,hi]
      by_contra hn
      rw [hh j hn] at hi
      exact hn hi
    · simp [record,hz,hi,o.missing h none he]
  · exact (congrArg (o.record H z v h) (hh i hi)).symm.trans (o.shifted H z v h i)

def revise (z : X) : Role A Port → Role A Port
  | .blank => .blank
  | .inp i => .inp (o.record H z z i)
  | .wit a s b h =>
    .wit a s (o.newBit H z a.lab b) (o.record H z (some (b,A.r z)) h)

def freshPkt (z : X) : Pkt A := o.send (fun i => o.revise H z (p z i)) .blank
def freshNames (z : X) := (insert z (D z).L).filter (fun a => A.r a ∈ o.S)

def request (z : X) : Request A := ⟨o.freshPkt H z,o.freshNames z,o.χ z⟩

theorem freshRole (z : X) (i) :
    o.freshPkt H z (o.sh.g i) = o.revise H z (p z i) := o.sent _ _ _

theorem pull {z : X} {i} (h : i ∈ dom (o.freshPkt H z)) :
    ∃ j, o.sh.g j = i ∧ j ∈ dom (p z) := by
  by_cases he : ∃ j, o.sh.g j = i
  · obtain ⟨j,rfl⟩ := he
    exact ⟨j,rfl,fun e => h (by rw [freshRole,e];rfl)⟩
  · exact (h (o.missing _ _ he)).elim

theorem pullWit {z : X} {i b s e k} (h : o.freshPkt H z i = .wit b s e k) :
    ∃ j f t, p z j = .wit b s f t ∧ e = o.newBit H z b.lab f := by
  obtain ⟨j,rfl,_⟩ := o.pull H (z := z) (i := i) (by simp [dom,h])
  rw [freshRole] at h
  cases hj : p z j <;> rw [hj] at h <;> cases h
  exact ⟨_,_,_,hj,rfl⟩

theorem bitTrue {z l b} (h : o.newBit H z l b = true) :
    b = true ∧ o.keep H z l := by
  unfold newBit at h
  split at h
  next e => exact ⟨h,e⟩
  next => contradiction

theorem validNew {z : X} {r : Role A Port} (hv : valid (A.r z) r) :
    valid (o.ρ (A.r z)) (o.revise H z r) := by
  have up := o.up (A.r z)
  cases r with
  | blank => trivial
  | inp i =>
    refine ⟨o.recordFinite H z z hv.1,?_⟩
    intro t x hx
    by_cases he : ∃ j, o.sh.g j = t
    · obtain ⟨j,rfl⟩ := he
      rw [shifted] at hx
      exact (hv.2 _ _ hx).trans up
    by_cases hd : t = o.sh.d
    · subst t
      rw [atD] at hx
      split at hx
      · contradiction
      · cases hx; exact up
    · rw [o.absent _ _ _ _ he hd] at hx
      contradiction
  | wit a s b k =>
    refine ⟨o.recordFinite H z _ hv.1,?_⟩
    have h := hv.2
    split at h
    next he => rw [if_pos he]; exact h.trans_le up
    next he =>
      rw [if_neg he]
      refine ⟨h.1.trans up,?_⟩
      intro hb
      obtain ⟨ht,hk⟩ := o.bitTrue H hb
      rw [keep,if_neg he] at hk
      rw [h.2 ht,o.stay _ hk.1]

theorem legalNew (h : Rows A L D p) (z) : Legal (o.ρ (A.r z)) (o.freshPkt H z) := by
  have hz := h.law z
  refine ⟨?_,?_,?_,?_⟩
  · apply (hz.finite.image o.sh.g).subset
    intro i hi
    obtain ⟨j,rfl,hj⟩ := o.pull H hi
    exact ⟨_,hj,rfl⟩
  · obtain ⟨i,k,hi⟩ := hz.input
    exact ⟨o.sh.g i,o.record H z z k,by rw [freshRole,hi];rfl⟩
  · intro i j a b s t e f k u he hf ha
    obtain ⟨i',e',k',hi,rfl⟩ := o.pullWit H he
    obtain ⟨j',f',u',hj,rfl⟩ := o.pullWit H hf
    rw [hz.con _ _ _ _ _ _ _ _ _ _ hi hj ha,ha]
  · intro i
    by_cases hi : o.freshPkt H z i = .blank
    · rw [hi]; trivial
    obtain ⟨j,rfl,_⟩ := o.pull H (z := z) (i := i) hi
    rw [freshRole]
    exact o.validNew H (hz.role j)

theorem activeNew (h : Rows A L D p) (locks : o.Holds H) {z : X} {l}
    (ha : active (o.freshPkt H z) l) :
    (if l.1 then l.2 ∈ (o.c (o.ρ (A.r z))).k (A.r l.2)
     else A.v l.2 ∈ (o.c (o.ρ (A.r z))).t (A.r l.2)) ∧ A.v l.2 ∈ o.a.C := by
  obtain ⟨i,a,s,k,hi,rfl⟩ := ha
  obtain ⟨j,e,t,hj,hb⟩ := o.pullWit H hi
  obtain ⟨ht,hk⟩ := o.bitTrue H hb.symm
  have hv := (h.law z).role j
  rw [hj,valid] at hv
  unfold keep at hk
  split at hk
  next he =>
    rw [if_pos he]
    exact ⟨hk.2,(locks.rules _ _ hk.1).2.1⟩
  next he =>
    rw [if_neg he] at hv ⊢
    rw [hv.2.2 ht,o.stay _ hk.1]
    exact ⟨hk.2.2,hk.2.1⟩

theorem permit (h : Rows A L D p) (locks : o.Holds H) (z : X) :
    Permitted (o.ρ (A.r z)) (o.c (o.ρ (A.r z))) o.a (o.request H z) := by
  refine ⟨o.legalNew H h z,?_,?_,fun _ ha => (o.activeNew H h locks ha).1,
    fun _ ha => (o.activeNew H h locks ha).2⟩
  · intro x hx
    have hm := (Finset.mem_filter.mp hx).1
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact o.up _
    · exact ((h.fits z).names _ hm).trans (o.up _)
  · intro i
    change lives o.a.C i (o.freshPkt H z i)
    by_cases he : o.freshPkt H z i = .blank
    · rw [he]; trivial
    obtain ⟨j,rfl,_⟩ := o.pull H (z := z) (i := i) he
    rw [freshRole]
    cases p z j
    · trivial
    · exact ⟨o.sh.gd _,o.recordIn _ _ _ _⟩
    · exact ⟨o.sh.gd _,o.recordIn _ _ _ _⟩

def limits (z : X) : Cap X :=
  let b := o.common H (o.ρ (A.r z))
  ⟨b.q ∩ (D z).q,fun i => b.t i ∩ (D z).tags i,
    fun i => b.k i ∩ (if i < A.r z then (D z).K i else Set.univ),Set.univ⟩

theorem fineLimits (h : Rows A L D p) (locks : o.Holds H) (z : X) :
    Fine L (o.ρ (A.r z)) (o.limits H z) := by
  have hc := o.fineCommon (j := o.ρ (A.r z)) (H := H) h (fun i _ => locks.large i)
  have hd := h.ready z
  refine ⟨inter_mem (f := (L.nat : Filter ℕ)) hc.q hd.q,
    fun i => inter_mem (f := (L.tag : Filter Port)) (hc.t i) (hd.t i),?_,
    Filter.univ_mem (f := (L.tag : Filter Port))⟩
  intro i hi
  apply inter_mem (f := (L.lev i : Filter X)) (hc.k i hi)
  split
  next hx => exact hd.k _ hx
  next => exact Filter.univ_mem

structure Placed (z y : X) : Prop where
  mem : y ∈ U
  lev : A.r y = o.ρ (A.r z)
  box : Below (o.ρ (A.r z)) (D y) (o.limits H z)
  frozen : o.still H z → y = z
  role : ∀ i, p y (o.sh.g i) = o.revise H z (p z i)
  extra : ∀ i ∈ dom (p y), (¬∃ j, o.sh.g j = i) →
    o.a.paint i = (coarse (p y i),o.χ z)
  names : ¬ o.still H z →
    o.freshNames z ⊆ (D y).L ∧ (∀ x ∈ (D y).L, A.v x ∈ o.a.C → x ∈ o.freshNames z)

theorem stillBound (locks : o.Holds H) {z} (hz : o.still H z) :
    z ∈ U ∧ Bound (A.r z) D p (o.common H (A.r z)) {i | o.sh.g i = i} z :=
  (locks.rules _ _ hz.2).2.2 hz.1

theorem bitSame (h : Rows A L D p) (locks : o.Holds H) {z} (hz : o.still H z)
    {i a s b k} (e : p z i = .wit a s b k) : o.newBit H z a.lab b = b := by
  cases b with
  | false => simp [newBit]
  | true =>
    have hbit := (o.stillBound H locks hz).2.bits a.lab ⟨i,a,s,k,e,rfl⟩
    have hv := (h.law z).role i
    rw [e,valid] at hv
    apply if_pos
    unfold keep
    rw [o.stay _ hz.1]
    split at hbit
    next he =>
      rw [if_pos he] at hv ⊢
      have hj := hv.2
      exact ⟨by have u := hbit.1; rwa [if_pos hj] at u,
        hbit.2 ⟨A.r z,by omega⟩ hj⟩
    next he =>
      rw [if_neg he] at hv ⊢
      exact ⟨(hv.2.2 rfl) ▸ hz.1,hbit⟩

theorem frozenRole (h : Rows A L D p) (locks : o.Holds H) {z} (hz : o.still H z) (i : Port) :
    p z (o.sh.g i) = o.revise H z (p z i) := by
  have pos := (o.stillBound H locks hz).2.pos
  have he : p z (o.sh.g i) = p z i := by
    by_cases hi : p z i = .blank
    · rw [hi]
      by_contra hg
      have eq : o.sh.g (o.sh.g i) = o.sh.g i := loc_mem pos (i := o.sh.g i) hg
      exact hg ((congrArg (p z) (o.sh.g.injective eq)).trans hi)
    exact congrArg (p z) (show o.sh.g i = i from loc_mem pos hi)
  rw [he]
  have hp := pos i
  cases e : p z i with
  | blank => rfl
  | inp t =>
    rw [e,lives] at hp
    rw [revise,o.recordSame H hz _ _ hp.2]
  | wit a s b k =>
    rw [e,lives] at hp
    rw [revise,o.bitSame H h locks hz e,o.recordSame H hz _ _ hp.2]

theorem place (h : Rows A L D p) (locks : o.Holds H) (z : X) : ∃ y, o.Placed H z y := by
  by_cases hz : o.still H z
  · obtain ⟨hu,hb⟩ := o.stillBound H locks hz
    have fixed := o.stay _ hz.1
    refine ⟨z,hu,fixed.symm,?_,fun _ => rfl,o.frozenRole H h locks hz,?_,
      fun hn => (hn hz).elim⟩
    · unfold limits
      rw [fixed]
      refine ⟨fun i hi => ⟨hb.later.q hi,hi⟩,fun i x hx => ⟨hb.later.t i hx,hx⟩,?_⟩
      intro i hi x hx
      exact ⟨hb.later.k i hi hx,by rwa [if_pos hi]⟩
    · intro i hi hn
      exact (hn ⟨i,loc_mem hb.pos hi⟩).elim
  · obtain ⟨y,hy,hl,hb,hr⟩ := o.fill _ (o.land _) _ (o.permit H h locks z)
      _ (o.fineLimits H h locks z)
    refine ⟨y,hy,hl,hb,fun he => (hz he).elim,?_,?_,fun _ => ⟨hr.keep,hr.extra⟩⟩
    · intro i
      exact (hr.exactOn _ (o.sh.gd i)).trans (o.freshRole H z i)
    · intro i hi hn
      apply hr.paint i hi
      intro he
      exact hi ((hr.exactOn i he).trans (o.missing (fun j => o.revise H z (p z j)) .blank hn))

/- Verify each side separately. The Q guard forces the new guard rank
   to reach the new witness rank, so the finite intersection of
   allowances includes the one used at the witness. -/

variable {o H} {x y z w : X}

theorem Placed.carry (hx : o.Placed H x y) (a : X) (hs : A.r a ∈ o.S)
    (hg : a ∈ (D x).L ∨ x = a) : a ∈ (D y).L ∨ y = a := by
  by_cases he : o.still H x
  · rwa [hx.frozen he]
  · left
    exact (hx.names he).1 (Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (hg.symm.imp_left Eq.symm),hs⟩)

theorem Placed.omit (hx : o.Placed H x y) (locks : o.Holds H)
    (a : X) (ha : a ∈ H (A.r a)) (hg : a ∉ (D x).L ∨ x = a) :
    a ∉ (D y).L ∨ y = a := by
  by_cases he : o.still H x
  · rwa [hx.frozen he]
  · left
    intro e
    have g := Finset.mem_filter.mp ((hx.names he).2 a e (locks.rules _ a ha).2.1)
    obtain ⟨g,hs⟩ := g
    have eq : x = a := hg.elim (fun he => (Finset.mem_insert.mp g).resolve_right he |>.symm) id
    exact he (eq.symm ▸ (show o.still H a from ⟨hs,ha⟩))

theorem Placed.guardP (hx : o.Placed H x y) {a : X} {n m : ℕ} {b : Bool}
    (hc : current A D (false,a) false b n x) :
    current A D (false,a) false (o.newBit H z (false,a) b) m y := by
  simp [current] at hc ⊢
  by_cases e : A.r a ∈ (D y).q
  · by_cases f : A.v a ∈ (D y).tags (A.r a)
    · left
      have q := hx.box.q e
      have t := hx.box.t _ f
      have h1 := (hc.resolve_right (not_or.mpr ⟨not_not.mpr q.2, not_not.mpr t.2⟩))
      have hk : o.keep H z (false,a) := ⟨q.1,t.1⟩
      rwa [newBit,if_pos hk]
    · exact Or.inr (Or.inr f)
  · exact Or.inr (Or.inl e)

theorem Placed.guardQ (hx : o.Placed H x y) (hz : o.Placed H z w) {a : X} {b : Bool}
    (hc : current A D (true,a) false b (A.r z) x) :
    current A D (true,a) false (o.newBit H z (true,a) b) (A.r w) y := by
  simp [current] at hc ⊢
  obtain ⟨hr,hs,hb⟩ := hc
  have up := o.up (A.r z)
  have h1 := o.mono hs
  rw [hx.lev,hz.lev]
  refine ⟨hr.trans_le up,h1,?_⟩
  by_cases he : a ∈ (D y).K (A.r a)
  · left
    have hi := hr.trans_le hs
    have hh := hx.box.k _ (hi.trans_le (o.up _)) he
    have ha : a ∈ (D x).K (A.r a) := by
      have hh' := hh.2
      rwa [if_pos hi] at hh'
    have hn : a ∈ H (A.r a) := by
      have hh' := hh.1.1
      rwa [if_pos (hi.trans_le (o.up _))] at hh'
    have hk : o.keep H z (true,a) :=
      ⟨hn,hh.1.2 ⟨_,Nat.lt_succ_of_le h1⟩ (hr.trans_le up)⟩
    rw [newBit,if_pos hk]
    exact hb.resolve_right (not_not.mpr ha)
  · exact Or.inr he

theorem Placed.verified (hx : o.Placed H x y) (hz : o.Placed H z w) (locks : o.Holds H)
    (a : Mark A) (s b : Bool) (hc : current A D a.lab s b (A.r z) x) :
    current A D a.lab s (o.newBit H z a.lab b) (A.r w) y := by
  obtain ⟨⟨k,r⟩,m,i⟩ := a
  cases s with
  | false =>
    cases k
    · exact hx.guardP hc
    · exact hx.guardQ hz hc
  | true =>
    simp only [current,if_true,newBit] at hc ⊢
    split
    next e =>
      cases b
      · simp
      · cases k
        · exact hx.carry _ (show A.r r ∈ o.S ∧ _ from
            (show o.keep H z (false,r) from e)).1 hc
        · have h1 : o.keep H z (true,r) := e
          rw [keep,if_pos rfl] at h1
          exact hx.omit locks _ h1.1 hc
    next => simp

/- Readings at shifted times recover both old histories. At d the
   two old initial values are read. Checking at the changes of either
   history suffices by the definition of the local relation. -/

section
variable (o H) {Y : Type} {u : Port → Option Y} {v v' : Y}

theorem beforeD (x : X) (v : Y) (u : Port → Option Y) {t : Port} (ht : t < o.sh.d) :
    o.record H x v u t = none := by
  apply o.absent _ _ _ _ _ ht.ne
  rintro ⟨j,rfl⟩
  exact lt_asymm ht (o.sh.first j)

theorem readD (x : X) (same : o.still H x → v' = v) (r : Y) :
    reading (o.record H x v u) v' o.sh.d r ↔ v = r := by
  have hd := o.atD H x v u
  constructor
  · rintro (⟨hr,h⟩|⟨t,ht,he,_⟩)
    · have hh := h _ le_rfl
      rw [hd] at hh
      split at hh
      next h => exact (same h).symm.trans hr
      next => contradiction
    · rcases ht.eq_or_lt with ht|ht
      · rw [ht,hd] at he
        split at he
        · contradiction
        · exact Option.some.inj he
      · rw [o.beforeD H _ _ _ ht] at he
        contradiction
  · rintro rfl
    by_cases hs : o.still H x
    · left
      refine ⟨same hs,?_⟩
      intro q hq
      rcases hq.eq_or_lt with rfl|hlt
      · rw [hd,if_pos hs]
      · exact o.beforeD _ _ _ _ hlt
    · exact Or.inr ⟨_,le_rfl,hd.trans (if_neg hs),fun q h h' => (not_lt.mpr h' h).elim⟩

theorem readShift (x : X) (same : o.still H x → v' = v) (t : Port) (r : Y) :
    reading (o.record H x v u) v' (o.sh.g t) r ↔ reading u v t r := by
  have pull (j) (h : j ≤ t) : o.sh.g j ≤ o.sh.g t := o.sh.mono.monotone h
  have lift (q) (hq : q ≤ o.sh.g t) (hd : q ≠ o.sh.d)
      (e : ∀ j, q = o.sh.g j → j ≤ t → u j = none) :
      o.record H x v u q = none := by
    by_cases hx : ∃ i, o.sh.g i = q
    · obtain ⟨j,rfl⟩ := hx
      rw [shifted]
      exact e j rfl (o.sh.mono.le_iff_le.mp hq)
    · exact o.absent _ _ _ _ hx hd
  constructor
  · rintro (⟨hr,h⟩|⟨s,hs,he,h⟩)
    · left
      have hh := h _ (o.sh.first t).le
      rw [atD] at hh
      split at hh
      next g =>
        exact ⟨(same g).symm.trans hr, fun j hj =>
          (o.shifted H x v u j).symm.trans (h _ (pull j hj))⟩
      next => contradiction
    · by_cases ed : s = o.sh.d
      · subst s
        rw [atD] at he
        split at he
        · contradiction
        · exact Or.inl ⟨Option.some.inj he, fun j hj =>
            (o.shifted H x v u j).symm.trans (h _ (o.sh.first j) (pull _ hj))⟩
      · by_cases ex : ∃ j, o.sh.g j = s
        · obtain ⟨j,rfl⟩ := ex
          rw [shifted] at he
          exact Or.inr ⟨j,o.sh.mono.le_iff_le.mp hs,he, fun k hk kt =>
            (o.shifted H x v u k).symm.trans (h _ (o.sh.mono hk) (pull _ kt))⟩
        · rw [o.absent _ _ _ _ ex ed] at he
          contradiction
  · rintro (⟨rfl,h⟩|⟨s,hs,he,h⟩)
    · by_cases hx : o.still H x
      · left
        refine ⟨same hx,?_⟩
        intro q hq
        by_cases hd : q = o.sh.d
        · rw [hd,atD,if_pos hx]
        · exact lift _ hq hd (fun j _ => h j)
      · right
        exact ⟨_,(o.sh.first _).le,(o.atD H x v u).trans (if_neg hx),
          fun q hq he => lift _ he hq.ne' (fun j _ => h j)⟩
    · right
      refine ⟨_,pull s hs,(o.shifted H x v u s).trans he,?_⟩
      intro q hq ht
      apply lift _ ht ((o.sh.first s).trans hq).ne'
      rintro j rfl hj
      exact h j (o.sh.mono.lt_iff_lt.mp hq) hj

end

theorem Placed.checkEq (hx : o.Placed H x y) (hz : o.Placed H z w)
    (h : Rows A L D p) (locks : o.Holds H)
    {j} (a : Mark A) (s b : Bool) (u : IHst X Port) (v : WHst Port)
    (e : p z j = .wit a s b v) :
    check A D x z u a s b v ↔
      check A D y w (o.record H x x u) a s (o.newBit H z a.lab b)
        (o.record H z (some (b,A.r z)) v) := by
  have same (g : o.still H z) :
      some (o.newBit H z a.lab b,A.r w) = some (b,A.r z) := by
    rw [hz.frozen g,o.bitSame H h locks g e]
  constructor
  · rintro ⟨hc,hp⟩
    refine ⟨hx.verified hz locks _ _ _ hc,?_⟩
    intro t ht q c n hq hn
    by_cases hd : t = o.sh.d
    · subst t
      rw [o.readD H _ hx.frozen] at hq
      rw [o.readD H _ same] at hn
      cases hn
      exact hq ▸ hc
    by_cases hg : ∃ l, o.sh.g l = t
    · obtain ⟨l,rfl⟩ := hg
      rw [o.readShift H _ hx.frozen] at hq
      rw [o.readShift H _ same] at hn
      rw [shifted,shifted] at ht
      exact hp _ ht _ _ _ hq hn
    rw [o.absent _ _ _ _ hg hd,o.absent _ _ _ _ hg hd] at ht
    simp at ht
  · rintro ⟨cur,hp⟩
    constructor
    · by_cases hs : o.still H x ∧ o.still H z
      · rw [hx.frozen hs.1,hz.frozen hs.2,o.bitSame H h locks hs.2 e] at cur
        exact cur
      apply hp o.sh.d _ x b (A.r z) ((o.readD H _ hx.frozen _).mpr rfl)
        ((o.readD H _ same _).mpr rfl)
      rw [atD,atD]
      by_cases g : o.still H x
      · simp [show ¬o.still H z from fun he => hs ⟨g,he⟩]
      · simp [g]
    · intro t ht q c n hq hn
      exact hp (o.sh.g t) (by rwa [shifted,shifted]) _ _ _
        ((o.readShift H _ hx.frozen _ _).mpr hq) ((o.readShift H _ same _ _).mpr hn)

/- Transported ports determine all old comparisons. A common extra
   port forces equal coarse roles and equal original vertex colors,
   excluding an arrow both before and after transport. Input records
   distinguish the moved images and separate them from fixed ones. -/

theorem Placed.compare (hx : o.Placed H x y) (hz : o.Placed H z w)
    (h : Rows A L D p) (locks : o.Holds H) (i : Port) :
    localRel D x z (p x i) (p z i) ↔
      localRel D y w (p y (o.sh.g i)) (p w (o.sh.g i)) := by
  rw [hx.role,hz.role]
  cases ex : p x i <;> cases ez : p z i <;>
    simp only [revise,localRel,iff_self]
  · exact hx.checkEq hz h locks _ _ _ _ _ ez
  · exact and_congr_right (fun _ => hz.checkEq hx h locks _ _ _ _ _ ex)

theorem Placed.support (hx : o.Placed H x y) (i : Port) :
    o.sh.g i ∈ dom (p y) ↔ i ∈ dom (p x) := by
  simp only [dom,Set.mem_ofPred_eq,hx.role]
  cases p x i <;> simp [revise]

theorem Placed.same (hx : o.Placed H x y) (hz : o.Placed H z y)
    (h : Rows A L D p) : x = z := by
  obtain ⟨i,u,hu⟩ := (h.law x).input
  have eq := (hx.role i).symm.trans (hz.role i)
  rw [hu,revise] at eq
  cases e : p z i with
  | blank | wit => rw [e] at eq; contradiction
  | inp v =>
    rw [e,revise] at eq
    have he := congrFun (Role.inp.inj eq) o.sh.d
    rw [atD,atD] at he
    by_cases h1 : o.still H x <;> by_cases h2 : o.still H z <;> simp [h1,h2] at he
    · exact (hx.frozen h1).symm.trans (hz.frozen h2)
    · exact he

theorem Placed.reflect (hx : o.Placed H x y) (hz : o.Placed H z w)
    (h : Rows A L D p) (locks : o.Holds H) :
    relation D p x z ↔ relation D p y w := by
  constructor
  · intro r
    obtain ⟨i,hi,hj⟩ := r.1
    refine ⟨⟨_,(hx.support i).mpr hi,(hz.support i).mpr hj⟩,?_⟩
    intro j hy hw
    by_cases hj : ∃ k, o.sh.g k = j
    · obtain ⟨k,rfl⟩ := hj
      exact (hx.compare hz h locks k).mp
        (r.2 _ ((hx.support _).mp hy) ((hz.support _).mp hw))
    · exact (o.col _ _ r (Prod.mk.inj ((hx.extra j hy hj).symm.trans (hz.extra j hw hj))).2).elim
  · intro r
    obtain ⟨i,hi,hj⟩ := r.1
    have inside : ∃ k, o.sh.g k = i := by
      by_contra hn
      exact coarseDiff (r.2 _ hi hj) (Prod.mk.inj ((hx.extra i hi hn).symm.trans (hz.extra i hj hn))).1
    obtain ⟨k,rfl⟩ := inside
    exact ⟨⟨_,(hx.support _).mp hi,(hz.support _).mp hj⟩, fun j h1 h2 =>
      (hx.compare hz h locks j).mpr (r.2 _ ((hx.support j).mpr h1) ((hz.support j).mpr h2))⟩

end Options

theorem into (h : Rows A L D p) (U : Set X) (hU : U ∈ stack L.nat L.lev) :
    Shrinkable (relation D p) U := by
  obtain ⟨o⟩ := options h hU
  obtain ⟨H,hH⟩ := o.locks h
  choose f hf using o.place H h hH
  exact ⟨f,fun x y e => (hf x).same (e.symm ▸ hf y) h,fun x => (hf x).mem,
    fun x y => (hf x).reflect (hf y) h hH⟩

theorem result [Infinite X] (h : Enough A) : ¬ (type_of% @OMA.S_mo_506854.main.{u}) := by
  obtain ⟨L,D,p,hr⟩ := rowsExist h
  exact disprove (relation D p) (stack L.nat L.lev) (fixed (control hr)) (into hr)

/- Concrete realization. The size of level n is the size of the
   (n+2)-fold power set of ℕ. This suffices for arbitrary functions
   from the port set to role codes and arbitrary subsets of the union
   of the earlier levels. The type of names precedes all decoders. -/

namespace Concrete

open Cardinal Coding

def size (n : ℕ) : Cardinal.{0} := Cardinal.mk (Coding.Tree n)

theorem sz0 : size 0 = ℵ₀ := Cardinal.mk_nat
theorem szS (n : ℕ) : size (n+1) = 2 ^ size n := Cardinal.mk_set
theorem szMono : Monotone size := by
  apply monotone_nat_of_le_succ
  intro n
  rw [szS]
  exact (Cardinal.cantor _).le
theorem szNat (n : ℕ) : ℵ₀ ≤ size n :=
  sz0 ▸ (szMono (Nat.zero_le n))
theorem szPort (n : ℕ) : #Port ≤ size (n+1) := by
  rw [sizePort,aleph_one_le_iff,szS]
  exact (szNat n).trans_lt (Cardinal.cantor _)

variable {Y Z : Type} {k : ℕ}

theorem smProd (hy : #Y ≤ size k) (hz : #Z ≤ size k) : #(Y × Z) ≤ size k := by
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' hy hz).trans (mul_eq_self (szNat k)).le

theorem smSum (hy : #Y ≤ size k) (hz : #Z ≤ size k) : #(Y ⊕ Z) ≤ size k := by
  rw [mk_sum,lift_id,lift_id]
  exact (add_le_add hy hz).trans (add_eq_self (szNat k)).le

theorem smTiny [Countable Y] : #Y ≤ size k := mk_le_aleph0.trans (szNat k)

theorem smOpt (hy : #Y ≤ size k) : #(Option Y) ≤ size k := by
  rw [mk_option]
  exact (add_le_add hy (Cardinal.one_le_aleph0.trans (szNat k))).trans (add_eq_self (szNat k)).le

theorem smFun (hy : #Y ≤ size k) (hz : #Z ≤ size (k+1)) : #(Y → Z) ≤ size (k+1) := by
  rw [mk_arrow,lift_id,lift_id]
  apply (power_le_power_right hz).trans
  rw [szS,← Cardinal.power_mul]
  exact power_le_power_left (by exact two_ne_zero)
    ((mul_le_mul' le_rfl hy).trans (mul_eq_self (szNat k)).le)

theorem smFin (hy : #Y ≤ size k) : #(Finset Y) ≤ size k := by
  cases finite_or_infinite Y with
  | inl hf => exact smTiny
  | inr hi =>
    rw [mk_finset_of_infinite]
    exact hy

theorem smSet (hy : #Y ≤ size k) : #(Set Y) ≤ size (k+1) := by
  rw [mk_set,szS]
  exact power_le_power_left (by exact two_ne_zero) hy

theorem smSigma {T : Y → Type} (hy : #Y ≤ size k) (ht : ∀ y, #(T y) ≤ size k) :
    #(Σ y, T y) ≤ size k := by
  rw [mk_sigma]
  exact (sum_le_mk_mul_iSup _).trans ((mul_le_mul' hy (ciSup_le' ht)).trans
    (mul_eq_self (szNat k)).le)

theorem smCut {T : ℕ → Type} {n : ℕ} (ht : ∀ i, i ≤ n → #(T i) ≤ size k) :
    #({p : Σ i, T i // p.1 ≤ n}) ≤ size k := by
  let f : {p : Σ i, T i // p.1 ≤ n} → Σ i : Fin (n+1), T i.val :=
    fun p => ⟨⟨p.val.1,Nat.lt_succ_of_le p.property⟩,p.val.2⟩
  have fi : Function.Injective f := by
    have g : Function.LeftInverse
        (fun q : Σ i : Fin (n+1), T i.val => (⟨⟨q.1.val,q.2⟩,Nat.le_of_lt_succ q.1.isLt⟩ :
          {p : Σ i, T i // p.1 ≤ n})) f := fun _ => rfl
    exact g.injective
  exact (mk_le_of_injective fi).trans (smSigma smTiny (fun i => ht _ (Nat.le_of_lt_succ i.isLt)))

abbrev Fiber (n : ℕ) := Port × Coding.Tree (n+2)
abbrev Name := Σ n, Fiber n

theorem codeBound (n) : #(Bool × Fiber n) ≤ size (n+2) :=
  smProd smTiny (smProd (szPort (n+1)) le_rfl)

def encode (n) : (Bool × Fiber n) ↪ Coding.Tree (n+2) :=
  (show Nonempty ((Bool × Fiber n) ↪ Coding.Tree (n+2)) from codeBound n).some

def label : Lab Name ↪ Point where
  toFun l := ⟨l.2.1 + 2,encode l.2.1 (l.1,l.2.2)⟩
  inj' := by
    rintro ⟨b,n,x⟩ ⟨d,m,y⟩ e
    have h : n+2 = m+2 := (Sigma.mk.inj_iff.mp e).1
    obtain rfl : n = m := by omega
    have he : encode n (b,x) = encode n (d,y) := eq_of_heq (Sigma.mk.inj_iff.mp e).2
    have u := (encode n).injective he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
    rfl

def frame : Frame Name Port := ⟨Sigma.fst,fun x => x.2.1,label⟩

instance : Infinite Name := by
  obtain ⟨i,_⟩ := above Set.countable_empty
  let f := fun n : ℕ => (⟨n,i,(∅ : Set (Coding.Tree (n+1)))⟩ : Name)
  exact Infinite.of_injective f (by intro n m h; exact (Sigma.mk.inj_iff.mp h).1)

abbrev Low (n : ℕ) := {x : Name // frame.r x ≤ n}
abbrev Prev (n : ℕ) := {x : Name // frame.r x < n}

theorem lowBound (n) : #(Low n) ≤ size (n+2) := by
  apply smCut (T := Fiber) (n := n)
  exact fun i hi => smProd (szPort _) (szMono (Nat.add_le_add_right hi _))

theorem prevBound (n) : #(Prev n) ≤ size (n+1) := by
  cases n with
  | zero =>
    have h : IsEmpty (Prev 0) := ⟨fun x => Nat.not_lt_zero _ x.property⟩
    exact smTiny
  | succ n =>
    let f : Prev (n+1) → Low n := fun x => ⟨x.val,Nat.le_of_lt_succ x.property⟩
    have hi : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun x : Low n => x.val) e)
    exact (mk_le_of_injective hi).trans (lowBound n)

theorem smIndex (n) (l : Lab Name) (h : frame.r l.2 ≤ n) :
    #(Ix frame l) ≤ size (n+2) := by
  have le : (frame.key l).1 ≤ n+2 := Nat.add_le_add_right h 2
  have small : #(Small (frame.key l).1) ≤ size (n+2) :=
    smCut (T := Coding.Tree) (fun i hi => szMono (hi.trans le))
  have row : #(Coding.Row (Small (frame.key l).1)) ≤ size (n+2) :=
    smSum smTiny (smProd smTiny small)
  let f : Coding.Row (Small (frame.key l).1) ⊕ Finset (Coding.Row (Small (frame.key l).1)) →
      Letter (Coding.Row (Small (frame.key l).1)) := Sum.elim Letter.row Letter.col
  have sur : Function.Surjective f := by
    rintro (x|s)
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr s,rfl⟩
  exact smFun smTiny ((mk_le_of_surjective sur).trans (smSum row (smFin row)))

abbrev MCode (n : ℕ) := Σ l : Bool × Low n, ℕ × Ix frame (l.1,l.2.val)
abbrev RCode (n : ℕ) := Unit ⊕ (Port → Option (Low n)) ⊕ MCode n × Bool × Bool × WHst Port
abbrev DCode (n : ℕ) := Set ℕ × (ℕ → Set Port) × (ℕ → Set (Prev n)) × Finset (Low n)
abbrev Raw (n : ℕ) := DCode n × (Port → RCode n)

theorem rawBound (n) : #(Raw n) ≤ size (n+2) := by
  have sm : #(MCode n) ≤ size (n+2) :=
    smSigma (smProd smTiny (lowBound n))
      (fun l => smProd smTiny (smIndex _ _ l.2.property))
  have sr : #(RCode n) ≤ size (n+2) :=
    smSum smTiny (smSum (smFun (szPort n) (smOpt (lowBound n)))
      (smProd sm (smProd smTiny (smProd smTiny (smFun (szPort n) smTiny)))))
  have sd : #(DCode n) ≤ size (n+2) :=
    smProd (smSet smTiny) (smProd (smFun smTiny (smSet (szPort n)))
      (smProd (smFun smTiny (smSet (prevBound n))) (smFin (lowBound n))))
  exact smProd sd (smFun (szPort n) sr)

def markRead {n} (m : MCode n) : Mark frame := ⟨(m.1.1,m.1.2.val),m.2.1,m.2.2⟩

def roleRead {n} : RCode n → Role frame Port
  | .inl _ => .blank
  | .inr (.inl f) => .inp (fun i => (f i).map Subtype.val)
  | .inr (.inr (m,s,b,h)) => .wit (markRead m) s b h

theorem rolePre {n} {r : Role frame Port} (hr : valid n r) :
    ∃ e : RCode n, roleRead e = r := by
  cases r with
  | blank => exact ⟨.inl (),rfl⟩
  | inp f =>
    have ex (t : Port) : ∃ x : Option (Low n), x.map Subtype.val = f t := by
      cases he : f t with
      | none => exact ⟨none,rfl⟩
      | some x => exact ⟨some ⟨x,hr.2 t x he⟩,rfl⟩
    choose g hg using ex
    exact ⟨.inr (.inl g),congrArg Role.inp (funext hg)⟩
  | wit m s b h =>
    have le : frame.r m.lab.2 ≤ n := by
      have hu := hr.2
      split at hu
      · exact hu.le
      · exact hu.1
    exact ⟨.inr (.inr (⟨(m.lab.1,⟨m.lab.2,le⟩),m.layer,m.idx⟩,s,b,h)),rfl⟩

def infoRead {n} (c : DCode n) : Info Name :=
  ⟨c.1,c.2.1,fun i => Subtype.val '' c.2.2.1 i,c.2.2.2.image Subtype.val⟩

theorem infoPre {n} {d : Info Name} (h : Fits frame n d) :
    ∃ c : DCode n, infoRead c = d := by
  let K := fun i => {x : Prev n | x.val ∈ d.K i}
  let M : Finset (Low n) := d.L.subtype (fun x => frame.r x ≤ n)
  have he : (fun i => Subtype.val '' K i) = d.K := by
    ext i x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy,fun hx => ⟨⟨x,h.before i _ hx⟩,hx,rfl⟩⟩
  have hm : M.image Subtype.val = d.L := by
    ext x
    simp [M]
    exact h.names x
  refine ⟨(d.q,d.tags,K,M),?_⟩
  change (⟨d.q,d.tags,fun i => Subtype.val '' K i,M.image Subtype.val⟩ : Info Name) = d
  rw [he,hm]

def Candidate (L : Filters Name) (n : ℕ) (b : Info Name × Pkt frame) :=
  Fits frame n b.1 ∧ Ready L n b.1 ∧ Legal n b.2

def readRaw {n} (r : Raw n) : Info Name × Pkt frame := (infoRead r.1,fun i => roleRead (r.2 i))

theorem decode {L : Filters Name} {n} {b} (h : Candidate L n b) :
    ∃ e : Raw n, readRaw e = b := by
  obtain ⟨d,w⟩ := b
  obtain ⟨a,ha⟩ := infoPre h.1
  choose r hr using fun i => rolePre (h.2.2.role i)
  exact ⟨(a,r),Prod.ext ha (funext hr)⟩

theorem inhabited {L : Filters Name} {n}
    (earlier : ∀ i, i < n → ∀ᶠ x in (L.lev i : Filter Name), frame.r x = i) :
    ∃ b, Candidate L n b := by
  obtain ⟨a,_⟩ := usual_true.some
  obtain ⟨w,hw⟩ := basic (A := frame) a (allCap Name) n
  let d : Info Name := ⟨Set.univ,fun _ => Set.univ,fun i =>
    if i < n then {x | frame.r x = i} else ∅,∅⟩
  refine ⟨(d,w.packet),⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,hw.legal⟩
  · simp [d]
  · intro i x hx
    change x ∈ (if i < n then {x | frame.r x = i} else ∅) at hx
    split at hx
    next hi => exact (show frame.r x = i from hx).trans_lt hi
    next => exact hx.elim
  · exact fun i hi => if_neg (not_lt.mpr hi)
  · exact Filter.univ_mem (f := (L.nat : Filter ℕ))
  · exact fun i => Filter.univ_mem (f := (L.tag : Filter Port))
  · intro i hi
    change d.K i ∈ L.lev i
    simp only [d,if_pos hi]
    exact earlier _ hi

theorem surj {L : Filters Name} {n} (e : ∃ b, Candidate L n b) :
    ∃ f : Coding.Tree (n+2) → Info Name × Pkt frame,
      (∀ t, Candidate L n (f t)) ∧ ∀ b, Candidate L n b → ∃ t, f t = b := by
  obtain ⟨b,hb⟩ := e
  obtain ⟨k⟩ := (show Nonempty (Raw n ↪ Coding.Tree (n+2)) from rawBound n)
  let g := Function.extend k readRaw (fun _ => b)
  let f (t) := if Candidate L n (g t) then g t else b
  refine ⟨f,?_,?_⟩
  · intro t
    unfold f
    split <;> assumption
  · intro u hu
    obtain ⟨r,hr⟩ := decode hu
    have hh : g (k r) = u := (k.injective.extend_apply _ _ r).trans hr
    exact ⟨k r,by simp [f,hh,hu]⟩

theorem enough : Enough frame := by
  intro n L earlier
  obtain ⟨f,hf,hg⟩ := surj (inhabited earlier)
  let key (x : Name) : Coding.Tree (n+2) :=
    if h : x.1 = n then cast (congrArg (fun i => Coding.Tree (i+2)) h) x.2.2
    else (∅ : Set (Coding.Tree (n+1)))
  let D := fun x => (f (key x)).1
  let p := fun x => (f (key x)).2
  have full : Universal frame L n D p := by
    intro w hw d hd hr v
    obtain ⟨t,ht⟩ := hg (d,w) ⟨hd,hr,hw⟩
    let x : Name := ⟨n,v,t⟩
    have he : key x = t := by simp [key,x]
    refine ⟨x,rfl,rfl,?_,?_⟩
    · simp [D,he,ht]
    · simp [p,he,ht]
  obtain ⟨W,hW⟩ := existsComplete earlier full
  exact ⟨⟨D,p,W⟩,fun x _ => (hf (key x)).2.2,fun x _ => (hf (key x)).1,
    fun x _ => (hf (key x)).2.1,full,hW⟩

end Concrete
end Build

theorem not_main : ¬ (type_of% @OMA.S_mo_506854.main.{u}) :=
  Build.result Build.Concrete.enough

end
end OMA.S_mo_506854
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506854.main) := OMA.S_mo_506854.not_main
