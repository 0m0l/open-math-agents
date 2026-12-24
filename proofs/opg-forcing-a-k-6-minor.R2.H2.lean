import OMAReductions.R_opg_forcing_a_k_6_minor_R2

/- Credit: Astra 6.3 Medium.
This proves the K₆ case of Mader's extremal theorem (W. Mader,
Homomorphiesätze für Graphen, Math. Ann. 178 (1968), 154–168).
We work inside an arbitrary finite vertex set, counting edges twice.
A minimal counterexample has many triangles on each edge, so a
low-degree vertex either has a dense neighbourhood for the previous
minor bound or falls into one of two exceptions. In the first, an
outside component augments the neighbourhood because its boundary
cannot be a clique. In the second, a 4-regular graph on seven vertices,
we find a triangle and match the other four vertices into two branches.
Contractions are lifted explicitly to connected branch sets. -/

open Finset SimpleGraph OMA.S_opg_forcing_a_k_6_minor
open scoped Classical

namespace DenseMinor

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {k : ℕ}

def joined (G : SimpleGraph V) (C : Set V) :=
  C.Nonempty ∧ ∀ P : V → Prop, (∀ x ∈ C, ∀ y ∈ C, G.Adj x y → (P x ↔ P y)) →
    ∀ x ∈ C, ∀ y ∈ C, P x ↔ P y

def touch (G : SimpleGraph V) (A B : Set V) :=
  ∃ x ∈ A, ∃ y ∈ B, G.Adj x y

def Model (G : SimpleGraph V) (S : Finset V) (k : ℕ) :=
  ∃ B : Fin k → Set V, (∀ i, B i ⊆ ↑S) ∧ (∀ i, joined G (B i)) ∧
    (Pairwise fun i j => Disjoint (B i) (B j)) ∧ ∀ i j, i ≠ j → touch G (B i) (B j)

lemma single (G : SimpleGraph V) (x : V) : joined G {x} := by
  refine ⟨⟨x,rfl⟩,?_⟩
  intro P _ a ha b hb
  have ha' : a = x := ha
  have hb' : b = x := hb
  rw [ha',hb']

lemma union_join {A B : Set V} (ha : joined G A) (hb : joined G B) (e : touch G A B) :
    joined G (A ∪ B) := by
  obtain ⟨u,hu,v,hv,d⟩ := e
  refine ⟨⟨u,.inl hu⟩,?_⟩
  intro P h
  have t (x) (hx : x ∈ A ∪ B) : P x ↔ P u := by
    rcases hx with a|b
    · exact ha.2 P (fun i hi j hj => h i (.inl hi) j (.inl hj)) x a u hu
    · exact (hb.2 P (fun i hi j hj => h i (.inr hi) j (.inr hj)) x b v hv).trans
        (h u (.inl hu) v (.inr hv) d).symm
  exact fun x hx y hy => (t x hx).trans (t y hy).symm

lemma connected {A : Set V} (h : joined G A) : (G.induce A).Connected := by
  let : Nonempty A := h.1.to_subtype
  constructor
  intro x y
  let P (u : V) := ∃ hu : u ∈ A, (G.induce A).Reachable x ⟨u,hu⟩
  have step (u) (hu : u ∈ A) (v) (hv : v ∈ A) (e : G.Adj u v) : P u ↔ P v := by
    have d : (G.induce A).Adj ⟨u,hu⟩ ⟨v,hv⟩ := e
    exact ⟨fun ⟨_,a⟩ => ⟨hv,a.trans d.reachable⟩,fun ⟨_,a⟩ => ⟨hu,a.trans d.symm.reachable⟩⟩
  obtain ⟨_,p⟩ := (h.2 P step _ x.property _ y.property).mp ⟨x.property,.rfl⟩
  exact p

lemma Model.finish (h : Model G S k) : HasCompleteMinor G k := by
  obtain ⟨B,_,j,d,e⟩ := h
  exact ⟨B,fun i => connected (j i),d,e⟩

lemma Model.mono {L : Finset V} (h : Model G S k) (s : S ⊆ L) : Model G L k := by
  obtain ⟨B,a,j,d,e⟩ := h
  exact ⟨B,fun i x hx => s (a i hx),j,d,e⟩

lemma Model.cone {L : Finset V} {v : V} (h : Model G L k) (s : L ⊆ S) (hv : v ∈ S)
    (ad : ∀ u ∈ L, G.Adj v u) : Model G S (k+1) := by
  obtain ⟨B,a,j,d,e⟩ := h
  let C : Fin (k+1) → Set V := Fin.cons {v} B
  have C0 : C 0 = {v} := rfl
  have cs (i : Fin k) : C i.succ = B i := by simp [C]
  have dis (i) : Disjoint {v} (B i) :=
    Set.disjoint_singleton_left.mpr fun m => (ad _ (a i m)).ne rfl
  refine ⟨C,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact Set.singleton_subset_iff.mpr hv
    | succ i => rw [cs]; exact fun _ hx => s (a i hx)
  · intro i
    cases i using Fin.cases with
    | zero => exact single _ _
    | succ i => rw [cs]; exact j i
  · intro i l ne
    cases i using Fin.cases <;> cases l using Fin.cases <;> simp only [C0,cs]
    · exact False.elim (ne rfl)
    · exact dis _
    · exact (dis _).symm
    · exact d (fun eq => ne (congrArg Fin.succ eq))
  · intro i l ne
    cases i using Fin.cases <;> cases l using Fin.cases <;> simp only [C0,cs]
    · exact False.elim (ne rfl)
    · rename_i l
      obtain ⟨x,hx⟩ := (j l).1
      exact ⟨v,rfl,x,hx,ad _ (a l hx)⟩
    · rename_i i
      obtain ⟨x,hx⟩ := (j i).1
      exact ⟨x,hx,v,rfl,(ad _ (a i hx)).symm⟩
    · exact e _ _ (fun eq => ne (congrArg Fin.succ eq))

def absorb (G : SimpleGraph V) (v : V) (C : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ x = v ∧ y ≠ v ∧ (∃ c ∈ C, G.Adj c y) ∨
      y = v ∧ x ≠ v ∧ ∃ c ∈ C, G.Adj c x
  symm := by
    constructor
    rintro x y (h|h|h)
    · exact .inl h.symm
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  loopless := by
    constructor
    rintro x (h|⟨a,b,_⟩|⟨a,b,_⟩) <;> first | exact h.ne rfl | exact b a

lemma lift_absorb {L : Finset V} {v : V} {C : Set V} (h : Model (absorb G v C) L k)
    (sub : L ⊆ S) (inside : C ⊆ ↑S) (away : ∀ c ∈ C, c ∉ L)
    (con : joined G C) (hook : ∃ c ∈ C, G.Adj v c) : Model G S k := by
  obtain ⟨B,s,j,d,e⟩ := h
  let A (i) := B i ∪ {x | v ∈ B i ∧ x ∈ C}
  obtain ⟨c,hc,vc⟩ := hook
  refine ⟨A,?_,?_,?_,?_⟩
  · intro i x hx
    exact hx.elim (fun m => sub (s i m)) (fun m => inside m.2)
  · intro i
    obtain ⟨u,hu⟩ := (j i).1
    refine ⟨⟨u,.inl hu⟩,?_⟩
    intro P hp
    have same (h : v ∈ B i) (x) (hx : x ∈ C) : P v ↔ P x :=
      (hp _ (.inl h) c (.inr ⟨h,hc⟩) vc).trans
        (con.2 P (fun a ha b hb => hp _ (.inr ⟨h,ha⟩) _ (.inr ⟨h,hb⟩)) c hc x hx)
    have main (x) (hx : x ∈ B i) (y) (hy : y ∈ B i) (a : (absorb G v C).Adj x y) :
        P x ↔ P y := by
      rcases a with a|⟨rfl,_,z,hz,zy⟩|⟨rfl,_,z,hz,zx⟩
      · exact hp x (.inl hx) y (.inl hy) a
      · exact (same hx z hz).trans (hp z (.inr ⟨hx,hz⟩) y (.inl hy) zy)
      · exact ((same hy z hz).trans (hp z (.inr ⟨hy,hz⟩) x (.inl hx) zx)).symm
    have all (x) (hx : x ∈ A i) : P u ↔ P x := by
      rcases hx with h|⟨a,b⟩
      · exact (j i).2 P main u hu x h
      · exact ((j i).2 P main u hu v a).trans (same a x b)
    exact fun x hx y hy => (all x hx).symm.trans (all y hy)
  · intro i l ne
    rw [Set.disjoint_left]
    rintro x (m|⟨a,b⟩) (n|⟨p,q⟩)
    · exact Set.disjoint_left.mp (d ne) m n
    · exact away x q (s i m)
    · exact away x b (s l n)
    · exact Set.disjoint_left.mp (d ne) a p
  · intro i l ne
    obtain ⟨x,hx,y,hy,ad⟩ := e i l ne
    rcases ad with a|⟨rfl,_,z,hz,zy⟩|⟨rfl,_,z,hz,zx⟩
    · exact ⟨x,.inl hx,y,.inl hy,a⟩
    · exact ⟨z,.inr ⟨hx,hz⟩,y,.inl hy,zy⟩
    · exact ⟨x,.inl hx,z,.inr ⟨hy,hz⟩,zx.symm⟩

noncomputable def N (G : SimpleGraph V) (S : Finset V) (x : V) := S.filter (G.Adj x)
noncomputable def mass (G : SimpleGraph V) (A B : Finset V) := ∑ x ∈ A, (N G B x).card

@[simp] lemma memN {x y : V} : y ∈ N G S x ↔ y ∈ S ∧ G.Adj x y := mem_filter

lemma Nsub (G : SimpleGraph V) (S : Finset V) (x : V) : N G S x ⊆ S :=
  filter_subset _ _

lemma Nera (G : SimpleGraph V) (S : Finset V) (x : V) : N G S x ⊆ S.erase x := by
  intro y hy
  obtain ⟨h,e⟩ := memN.mp hy
  exact mem_erase.mpr ⟨e.ne.symm,h⟩

lemma swapMass (G : SimpleGraph V) (A B : Finset V) : mass G A B = mass G B A := by
  simp only [mass,N,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [adj_comm]

lemma splitting {A B : Finset V} (h : Disjoint A B) :
    mass G (A ∪ B) (A ∪ B) = mass G A A + mass G B B + 2 * mass G A B := by
  have r (C : Finset V) : mass G (A ∪ B) C = mass G A C + mass G B C := sum_union h
  rw [r,swapMass G A (A ∪ B),swapMass G B (A ∪ B),r,r,swapMass G B A]
  omega

lemma massins {v : V} (h : v ∉ S) :
    mass G (insert v S) (insert v S) = mass G S S + 2 * (N G S v).card := by
  rw [← singleton_union, splitting (disjoint_singleton_left.mpr h)]
  simp [mass,N]

lemma drop {v : V} (h : v ∈ S) :
    mass G S S = mass G (S.erase v) (S.erase v) + 2 * (N G S v).card := by
  have he : N G (S.erase v) v = N G S v := by
    ext y
    simp only [memN,mem_erase]
    exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a => ⟨⟨a.2.ne.symm,a.1⟩,a.2⟩⟩
  simpa only [insert_erase h,he] using massins (G:=G) (notMem_erase v S)

lemma ceilingMass (G : SimpleGraph V) (S : Finset V) :
    mass G S S ≤ S.card * (S.card - 1) := by
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => (card_le_card (Nera G S x)).trans_eq (card_erase_of_mem hx)

lemma floorMass {d : ℕ} (h : ∀ x ∈ S, d ≤ (N G S x).card) :
    S.card * d ≤ mass G S S := by
  simpa [mass] using (sum_le_sum h)

lemma boost {v : V} (h : v ∈ S) (C : Set V) :
    mass (absorb G v C) S S + 2 * (N G S v).card =
    mass G S S + 2 * (N (absorb G v C) S v).card := by
  have same : mass (absorb G v C) (S.erase v) (S.erase v) =
      mass G (S.erase v) (S.erase v) := by
    apply sum_congr rfl
    intro x hx
    congr 1
    ext y
    simp only [memN,mem_erase,absorb,(mem_erase.mp hx).1,false_and,false_or]
    grind
  rw [drop (G:=G) h,drop (G:=absorb G v C) h,same]
  omega

def dense (k : ℕ) (G : SimpleGraph V) (S : Finset V) :=
  2*k*S.card < mass G S S + k*(k+1)

structure Critical (k : ℕ) (G : SimpleGraph V) (S : Finset V) : Prop where
  size : k+1 ≤ S.card
  many : dense k G S
  no : ¬Model G S (k+2)
  smaller : ∀ (H : SimpleGraph V) (L : Finset V), L.card < S.card →
    k+1 ≤ L.card → dense k H L → Model H L (k+2)

lemma Critical.more (h : Critical k G S) : k+2 ≤ S.card := by
  have t := h.size
  by_contra! bad
  have eq : S.card = k+1 := by omega
  have f := ceilingMass G S
  have m := h.many
  unfold dense at m
  rw [eq] at m f
  rw [Nat.add_sub_cancel] at f
  nlinarith

lemma Critical.few (h : Critical k G S) {L : Finset V} (s : L ⊆ S)
    (lt : L.card < S.card) (l : k+1 ≤ L.card) :
    mass G L L + k*(k+1) ≤ 2*k*L.card :=
  le_of_not_gt fun e => h.no ((h.smaller G L lt l e).mono s)

lemma Critical.deleted (h : Critical k G S) {v : V} (h₀ : v ∈ S) :
    mass G S S + k*(k+1) + 2*k ≤ 2*k*S.card + 2*(N G S v).card := by
  have a := h.more
  have b := card_erase_of_mem h₀
  have e := h.few (erase_subset v S) (by omega) (by omega)
  have w : (S.erase v).card + 1 = S.card := by omega
  rw [drop h₀,←w,mul_add (2*k) _ 1]
  omega

lemma Critical.deg (h : Critical k G S) {v : V} (h₀ : v ∈ S) :
    k+1 ≤ (N G S v).card := by
  have m := h.many
  unfold dense at m
  have d := h.deleted h₀
  omega

lemma Critical.low (h : Critical k G S) (hk : 2 ≤ k) :
    ∃ v ∈ S, (N G S v).card < 2*k := by
  have s := h.more
  obtain ⟨v,hv,m⟩ := exists_min_image S (fun x => (N G S x).card) (card_pos.mp (by omega))
  refine ⟨v,hv,?_⟩
  have e := h.deleted hv
  have f := floorMass (G:=G) (S:=S) (d:=(N G S v).card) m
  by_contra! bad
  nlinarith [Nat.mul_le_mul_left (S.card - 2) bad,
    Nat.sub_add_cancel (show 2 ≤ S.card by omega)]


lemma Critical.common (h : Critical k G S) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (e : G.Adj x y) : k ≤ (N G (N G S x) y).card := by
  let L := S.erase x
  let H := absorb G y {x}
  have yl : y ∈ L := mem_erase.mpr ⟨e.ne.symm,hy⟩
  have eq : N G (N G S x) y = N G S x ∩ N G S y := by ext z; simp; tauto
  rw [eq]
  have sub : N G S x ∪ N G S y ⊆ insert x (insert y (N H L y)) := by
    intro z hz
    simp only [mem_insert,memN]
    by_cases zx : z = x
    · exact .inl zx
    by_cases zy : z = y
    · exact .inr (.inl zy)
    right; right
    rcases mem_union.mp hz with a|a <;> obtain ⟨b,c⟩ := memN.mp a
    · exact ⟨mem_erase.mpr ⟨zx,b⟩,.inr (.inl ⟨rfl,zy,x,rfl,c⟩)⟩
    · exact ⟨mem_erase.mpr ⟨zx,b⟩,.inl c⟩
  have u := card_le_card sub
  have i := card_insert_le x (insert y (N H L y))
  have j := card_insert_le y (N H L y)
  have a := card_union_add_card_inter (N G S x) (N G S y)
  have b : (N G L y).card = (N G S y).card - 1 := by
    have n : N G L y = (N G S y).erase x := by ext z; simp [L,and_assoc]
    rw [n,card_erase_of_mem (memN.mpr ⟨hx,e.symm⟩)]
  have sm : L.card + 1 = S.card := by
    have := h.more
    dsimp [L]; rw [card_erase_of_mem hx]; omega
  have t := h.more
  have few : mass H L L + k*(k+1) ≤ 2*k*L.card := by
    apply le_of_not_gt
    intro hd
    have p := h.smaller H L (by omega) (by omega) hd
    apply h.no
    apply lift_absorb (G:=G) (v:=y) (C:={x}) p (erase_subset x S)
    · exact Set.singleton_subset_iff.mpr hx
    · exact fun c hc => by have e' : c = x := hc; simp [e',L]
    · exact single _ _
    · exact ⟨x,rfl,e.symm⟩
  have g : mass H L L + 2 * (N G L y).card =
      mass G L L + 2 * (N H L y).card := boost yl {x}
  have m := h.many
  unfold dense at m
  rw [←sm,mul_add,drop hx] at m
  change _ < mass G L L + _ + _ at m
  have dy := h.deg hy
  omega

lemma one {x : V} (hx : x ∈ S) (G : SimpleGraph V) : Model G S 1 := by
  refine ⟨fun _ => {x},fun _ => Set.singleton_subset_iff.mpr hx,fun _ => single _ _,?_,?_⟩
  · exact fun i j ne => False.elim (ne (Subsingleton.elim _ _))
  · exact fun i j ne => False.elim (ne (Subsingleton.elim _ _))

lemma triangle (h : Critical 1 G S) : False := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by have := h.more; omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (N G S x).card by have := h.deg hx; omega)
  obtain ⟨z,hz⟩ := card_pos.mp (h.common hx (memN.mp hy).1 (memN.mp hy).2)
  exact h.no (((one hz G).cone (Nsub _ _ _) hy (fun _ m => (memN.mp m).2)).cone
    (Nsub _ _ _) hx (fun _ m => (memN.mp m).2))


lemma component {X : Finset V} (ne : X.Nonempty) (G : SimpleGraph V) :
    ∃ C ⊆ X, joined G ↑C ∧ ∀ c ∈ C, ∀ z ∈ X, G.Adj c z → z ∈ C := by
  let T := X.powerset.filter (fun C : Finset V => joined G ↑C)
  obtain ⟨x,hx⟩ := ne
  have t : {x} ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
    by simpa using single G x⟩
  obtain ⟨C,hc,m⟩ := exists_max_image T card ⟨_,t⟩
  obtain ⟨p,j⟩ := mem_filter.mp hc
  have s := mem_powerset.mp p
  refine ⟨C,s,j,?_⟩
  intro c hc z hz a
  by_contra no
  have m' : C ∪ {z} ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset s (singleton_subset_iff.mpr hz)),?_⟩
    rw [coe_union,coe_singleton]
    exact union_join j (single G z) ⟨c,hc,z,rfl,a⟩
  have lt := m _ m'
  rw [union_comm,singleton_union,card_insert_of_notMem no] at lt
  omega

lemma splitMass {A C R : Finset V} (d : Disjoint C A) (r : R ⊆ A)
    (b : ∀ c ∈ C, ∀ x ∈ A, G.Adj c x → x ∈ R) :
    mass G (C ∪ A) (C ∪ A) + mass G R R =
    mass G (C ∪ R) (C ∪ R) + mass G A A := by
  have eq : mass G C A = mass G C R := by
    apply sum_congr rfl
    intro c hc
    have t : N G A c = N G R c := by
      ext x
      simp only [memN]
      exact ⟨fun ⟨m,e⟩ => ⟨b c hc x m e,e⟩,fun ⟨m,e⟩ => ⟨r m,e⟩⟩
    rw [t]
  rw [splitting d,splitting (d.mono_right r),eq]
  omega

lemma cliqueMass {R : Finset V} (h : ∀ y ∈ R, ∀ z ∈ R, y ≠ z → G.Adj y z) :
    8*R.card ≤ mass G R R + 20 := by
  have eq : mass G R R = R.card * (R.card-1) := by
    refine le_antisymm (ceilingMass G R) (floorMass ?_)
    intro x hx
    rw [←card_erase_of_mem hx]
    apply card_le_card
    intro z hz
    obtain ⟨ne,m⟩ := mem_erase.mp hz
    exact memN.mpr ⟨m,h x hx z m ne.symm⟩
  rw [eq]
  by_cases b : R.card ≤ 4
  · interval_cases R.card <;> decide
  · have a : R.card - 1 + 1 = R.card := by omega
    nlinarith

lemma boundary (h : Critical 4 G S) {v : V} (hv : v ∈ S)
    {L : Finset V} (l : L = N G S v)
    (s : (S \ insert v L).Nonempty) :
    ∃ C : Finset V, C ⊆ S \ insert v L ∧ joined G ↑C ∧
      ∃ y ∈ L, ∃ z ∈ L, y ≠ z ∧ ¬G.Adj y z ∧
        (∃ c ∈ C, G.Adj y c) ∧ (∃ c ∈ C, G.Adj z c) := by
  obtain ⟨C,sub,j,maxi⟩ := component s G
  let A := S \ C
  let R := L.filter fun y => ∃ c ∈ C, G.Adj y c
  have ls : L ⊆ S := l.symm ▸ Nsub G S v
  have a : insert v L ⊆ A := by
    intro x hx
    exact mem_sdiff.mpr ⟨insert_subset hv ls hx,fun hc => (mem_sdiff.mp (sub hc)).2 hx⟩
  have ra : R ⊆ A := fun x hx => a (mem_insert_of_mem (mem_filter.mp hx).1)
  have d : Disjoint C A := disjoint_left.mpr fun _ hc m => (mem_sdiff.mp m).2 hc
  have cs : C ⊆ S := fun _ hc => (mem_sdiff.mp (sub hc)).1
  have asub : A ⊆ S := sdiff_subset
  have eq : C ∪ A = S := union_sdiff_of_subset cs
  have b (c) (hc : c ∈ C) (x) (hx : x ∈ A) (e : G.Adj c x) : x ∈ R := by
    have m : x ∈ insert v L := by
      by_contra no
      exact (mem_sdiff.mp hx).2 (maxi c hc x (mem_sdiff.mpr ⟨asub hx,no⟩) e)
    refine mem_filter.mpr ⟨?_,c,hc,e.symm⟩
    rcases mem_insert.mp m with rfl|m
    · exact False.elim ((mem_sdiff.mp (sub hc)).2 (mem_insert_of_mem (l.symm ▸
        memN.mpr ⟨cs hc,e.symm⟩)))
    · exact m
  obtain ⟨c,hc⟩ := j.1
  have fa := h.few asub (card_lt_card ⟨asub,fun t => disjoint_left.mp d hc (t (cs hc))⟩)
    ((show 5 ≤ L.card by rw [l]; exact h.deg hv).trans
      (card_le_card (fun x hx => a (mem_insert_of_mem hx))))
  have rs : C ∪ R ⊆ S := union_subset cs (ra.trans asub)
  have vout : v ∉ C ∪ R := by
    intro m
    rcases mem_union.mp m with n|n
    · exact (mem_sdiff.mp (sub n)).2 (mem_insert_self _ _)
    · have x := (mem_filter.mp n).1
      rw [l] at x
      exact (memN.mp x).2.ne rfl
  have nbr : N G S c ⊆ C ∪ R := by
    intro x mx
    obtain ⟨m,e⟩ := memN.mp mx
    by_cases z : x ∈ C
    · exact mem_union_left _ z
    · exact mem_union_right _ (b c hc x (mem_sdiff.mpr ⟨m,z⟩) e)
  have fr := h.few rs (card_lt_card ⟨rs,fun t => vout (t hv)⟩)
    ((h.deg (cs hc)).trans (card_le_card nbr))
  refine ⟨C,sub,j,?_⟩
  by_contra no
  have clique : ∀ y ∈ R, ∀ z ∈ R, y ≠ z → G.Adj y z := by
    intro y hy z hz ne
    obtain ⟨m,u⟩ := mem_filter.mp hy
    obtain ⟨n,w⟩ := mem_filter.mp hz
    exact of_not_not fun g => no ⟨y,m,z,n,ne,g,u,w⟩
  have cm := cliqueMass clique
  have sp := splitMass d ra b
  rw [eq] at sp
  have e := card_union_of_disjoint d
  rw [eq] at e
  have f := card_union_of_disjoint (d.mono_right ra)
  have t := h.many
  unfold dense at t
  omega

def Claim (k : ℕ) (V : Type) := ∀ (G : SimpleGraph V) (S : Finset V),
  k+1 ≤ S.card → dense k G S → Model G S (k+2)

lemma enlarge (h : Critical 4 G S) (ih : Claim 3 V) {v : V} (hv : v ∈ S)
    {L : Finset V} (l : L = N G S v) (en : 6*L.card < mass G L L + 14)
    (few : mass G L L + 12 ≤ 6*L.card) : False := by
  have lc : 5 ≤ L.card := by rw [l]; exact h.deg hv
  have ls : L ⊆ S := l.symm ▸ Nsub G S v
  have sub := insert_subset hv ls
  have a : v ∉ L := by simp [l]
  have non : (S \ insert v L).Nonempty := by
    by_contra no
    have eq := Subset.antisymm sub (show S ⊆ insert v L from fun x hx =>
      of_not_not fun n => no ⟨x,mem_sdiff.mpr ⟨hx,n⟩⟩)
    have m := h.many
    unfold dense at m
    have e : N G L v = L := by
      ext x
      simp only [memN,l]; tauto
    rw [←eq,card_insert_of_notMem a,massins a,e] at m
    omega
  obtain ⟨C,cs,j,y,hy,z,hz,ne,no,hook,c,hc,t⟩ := boundary h hv l non
  let H := absorb G y ↑C
  have lt : (N G L y).card < (N H L y).card := by
    apply card_lt_card
    constructor
    · intro x hx
      exact memN.mpr ⟨(memN.mp hx).1,.inl (memN.mp hx).2⟩
    · intro bad
      exact no (memN.mp (bad (memN.mpr ⟨hz,.inr (.inl ⟨rfl,ne.symm,c,hc,t.symm⟩)⟩))).2
  have eq : mass H L L + 2 * (N G L y).card =
      mass G L L + 2 * (N H L y).card := boost hy ↑C
  have m := ih H L (by omega) (by unfold dense; omega)
  have ad (u) (hu : u ∈ L) : H.Adj v u := .inl (memN.mp (show u ∈ N G S v by rw [←l]; exact hu)).2
  have m' := m.cone (subset_insert v L) (mem_insert_self _ _) ad
  exact h.no (lift_absorb (C:=↑C) (v:=y) m' sub (fun _ x => (mem_sdiff.mp (cs x)).1)
    (fun _ x => (mem_sdiff.mp (cs x)).2) j hook)


lemma tpair {x y z : V} (e : G.Adj x y ∨ G.Adj x z) :
    touch G {x} {y,z} := by
  rcases e with h|h
  · exact ⟨x,rfl,y,Set.mem_insert _ _,h⟩
  · exact ⟨x,rfl,z,Set.mem_insert_of_mem _ rfl,h⟩

lemma tsym {A B : Set V} (t : touch G A B) : touch G B A := by
  obtain ⟨x,m,y,n,e⟩ := t
  exact ⟨y,n,x,m,e.symm⟩

lemma jpair {y z : V} (e : G.Adj y z) : joined G {y,z} := by
  rw [←Set.singleton_union]
  exact union_join (single _ _) (single _ _) ⟨y,rfl,z,rfl,e⟩

lemma pattern (a b c d e f g : V)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S)
    (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nae : a ≠ e) (naf : a ≠ f) (nag : a ≠ g)
    (nbc : b ≠ c) (nbd : b ≠ d) (nbe : b ≠ e) (nbf : b ≠ f) (nbg : b ≠ g)
    (ncd : c ≠ d) (nce : c ≠ e) (ncf : c ≠ f) (ncg : c ≠ g)
    (_nde : d ≠ e) (ndf : d ≠ f) (ndg : d ≠ g)
    (nef : e ≠ f) (neg : e ≠ g)
    (_nfg : f ≠ g)

    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (de : G.Adj d e) (fg : G.Adj f g)
    (ad : G.Adj a d ∨ G.Adj a e) (bd : G.Adj b d ∨ G.Adj b e) (cd : G.Adj c d ∨ G.Adj c e)
    (af : G.Adj a f ∨ G.Adj a g) (bf : G.Adj b f ∨ G.Adj b g) (cf : G.Adj c f ∨ G.Adj c g)
    (df : G.Adj d f ∨ G.Adj d g) : Model G S 5 := by
  have cross : touch G {d,e} {f,g} := by
    obtain ⟨x,m,y,n,h⟩ := tpair df
    exact ⟨x,(Set.singleton_subset_iff.mpr (show d ∈ ({d,e} : Set V) from Set.mem_insert _ _)) m,y,n,h⟩
  let W : Fin 5 → Set V := ![{a},{b},{c},{d,e},{f,g}]
  refine ⟨W,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · change ({a} : Set V) ⊆ ↑S
      simp [ha]
    · change ({b} : Set V) ⊆ ↑S
      simp [hb]
    · change ({c} : Set V) ⊆ ↑S
      simp [hc]
    · change ({d,e} : Set V) ⊆ ↑S
      exact Set.insert_subset hd (Set.singleton_subset_iff.mpr he)
    · change ({f,g} : Set V) ⊆ ↑S
      exact Set.insert_subset hf (Set.singleton_subset_iff.mpr hg)
  · intro i
    fin_cases i
    · exact single G a
    · exact single G b
    · exact single G c
    · exact jpair de
    · exact jpair fg
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact False.elim (ne rfl)
    · change Disjoint ({a} : Set V) {b}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff]
      grind
    · change Disjoint ({a} : Set V) {c}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff]
      grind
    · change Disjoint ({a} : Set V) {d,e}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
    · change Disjoint ({a} : Set V) {f,g}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
    · change Disjoint ({b} : Set V) {a}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff]
      grind
    · exact False.elim (ne rfl)
    · change Disjoint ({b} : Set V) {c}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff]
      grind
    · change Disjoint ({b} : Set V) {d,e}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
    · change Disjoint ({b} : Set V) {f,g}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
    · change Disjoint ({c} : Set V) {a}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff]
      grind
    · change Disjoint ({c} : Set V) {b}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff]
      grind
    · exact False.elim (ne rfl)
    · change Disjoint ({c} : Set V) {d,e}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
    · change Disjoint ({c} : Set V) {f,g}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
    · change Disjoint ({d,e} : Set V) {a}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
    · change Disjoint ({d,e} : Set V) {b}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
    · change Disjoint ({d,e} : Set V) {c}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
    · exact False.elim (ne rfl)
    · change Disjoint ({d,e} : Set V) {f,g}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
    · change Disjoint ({f,g} : Set V) {a}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
    · change Disjoint ({f,g} : Set V) {b}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
    · change Disjoint ({f,g} : Set V) {c}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
    · change Disjoint ({f,g} : Set V) {d,e}
      rw [Set.disjoint_left]
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
      grind
    · exact False.elim (ne rfl)
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact False.elim (ne rfl)
    · exact ⟨a,rfl,b,rfl,ab⟩
    · exact ⟨a,rfl,c,rfl,ac⟩
    · exact tpair ad
    · exact tpair af
    · exact ⟨b,rfl,a,rfl,ab.symm⟩
    · exact False.elim (ne rfl)
    · exact ⟨b,rfl,c,rfl,bc⟩
    · exact tpair bd
    · exact tpair bf
    · exact ⟨c,rfl,a,rfl,ac.symm⟩
    · exact ⟨c,rfl,b,rfl,bc.symm⟩
    · exact False.elim (ne rfl)
    · exact tpair cd
    · exact tpair cf
    · exact tsym (tpair ad)
    · exact tsym (tpair bd)
    · exact tsym (tpair cd)
    · exact False.elim (ne rfl)
    · exact cross
    · exact tsym (tpair af)
    · exact tsym (tpair bf)
    · exact tsym (tpair cf)
    · exact tsym cross
    · exact False.elim (ne rfl)


lemma matchNumbers (a b c d e f g h i j k l : ℕ)
    (A : a+b+c+d = 2) (B : e+f+g+h = 2) (C : i+j+k+l = 2)
    (D : a+e+i = 2) (E : b+f+j = 2)
    (F : c+g+k = 1) (_H : d+h+l = 1)
    (a' : a ≤ 1) (b' : b ≤ 1) (e' : e ≤ 1) (f' : f ≤ 1)
    (i' : i ≤ 1) (j' : j ≤ 1) :
    (0 < a+c ∧ 0 < e+g ∧ 0 < i+k ∧ 0 < b+d ∧ 0 < f+h ∧ 0 < j+l) ∨
    (0 < a+d ∧ 0 < e+h ∧ 0 < i+l ∧ 0 < b+c ∧ 0 < f+g ∧ 0 < j+k) := by
  have h1 : (0 < a+c ∧ 0 < e+g ∧ 0 < i+k) ∨ (0 < b+c ∧ 0 < f+g ∧ 0 < j+k) := by
    by_cases ha : 0 < a+c
    · by_cases he : 0 < e+g
      · by_cases hi : 0 < i+k
        · exact .inl ⟨ha,he,hi⟩
        · right; omega
      · right; omega
    · right; omega
  rcases h1 with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  · left; omega
  · right; omega

noncomputable def w (G : SimpleGraph V) (x y : V) : ℕ := if G.Adj x y then 1 else 0

lemma wle (G : SimpleGraph V) (x y : V) : w G x y ≤ 1 := by unfold w; split <;> omega
lemma wrev (G : SimpleGraph V) (x y : V) : w G x y = w G y x := by unfold w; rw [adj_comm]
lemma we {x y : V} (h : w G x y = 1) : G.Adj x y := by simpa [w] using h
lemma wo {x y z : V} (h : 0 < w G x y + w G x z) : G.Adj x y ∨ G.Adj x z := by
  by_contra! n
  simp [w,n.1,n.2] at h

lemma crossMass {R : Finset V} (d : ∀ x ∈ S, (N G S x).card = 4) (rs : R ⊆ S) :
    mass G R R + mass G R (S \ R) = R.card*4 := by
  have t : mass G R S = R.card * 4 := by
    unfold mass
    rw [sum_congr rfl (g:=fun _ => 4) (fun x m => d x (rs m))]
    simp
  have f : mass G (R ∪ S \ R) R = mass G R R + mass G (S \ R) R :=
    sum_union disjoint_sdiff_self_right
  rw [union_sdiff_of_subset rs,swapMass G S R,t,swapMass G (S \ R) R] at f
  exact f.symm

lemma nonedge {T : Finset V} (d : ∀ x ∈ S, (N G S x).card = 4)
    (n : S.card = 7) (ts : T ⊆ S) (tc : T.card = 3) :
    ∃ a ∈ S \ T, ∃ b ∈ S \ T, a ≠ b ∧ ¬G.Adj a b := by
  by_contra! cl
  have c := cliqueMass cl
  have a := crossMass d ts
  have b := crossMass d (show S \ T ⊆ S from sdiff_subset)
  rw [Finset.sdiff_sdiff_eq_self ts,swapMass G (S \ T) T] at b
  have f := ceilingMass G T
  rw [tc] at f
  have r := card_sdiff_of_subset ts
  omega


set_option maxHeartbeats 750000 in
lemma seven (n : S.card = 7) (r : ∀ x ∈ S, (N G S x).card = 4) :
    Model G S 5 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,m⟩ := card_pos.mp (show 0 < (N G S a).card by rw [r a ha]; decide)
  obtain ⟨hb,ab⟩ := memN.mp m
  have t := card_le_card (union_subset (Nsub G S a) (Nsub G S b))
  have h := card_union_add_card_inter (N G S a) (N G S b)
  rw [r a ha,r b hb] at h
  obtain ⟨c,mc⟩ := card_pos.mp (show 0 < (N G S a ∩ N G S b).card by omega)
  obtain ⟨ma,mb⟩ := mem_inter.mp mc
  obtain ⟨hc,ac⟩ := memN.mp ma
  have bc := (memN.mp mb).2
  have nab := ab.ne
  have nac := ac.ne
  have nbc := bc.ne
  let T : Finset V := {a,b,c}
  have ts : T ⊆ S := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have tc : T.card = 3 := by simp [T,nab,nac,nbc]
  obtain ⟨d,md,e,me,nde,missing⟩ := nonedge r n ts tc
  have hd := (mem_sdiff.mp md).1
  have he := (mem_sdiff.mp me).1
  let U : Finset V := {a,b,c,d,e}
  have us : U ⊆ S := insert_subset ha (insert_subset hb
    (insert_subset hc (insert_subset hd (singleton_subset_iff.mpr he))))
  have nad : a ≠ d := fun eq => (mem_sdiff.mp md).2 (by simp [T,←eq])
  have nae : a ≠ e := fun eq => (mem_sdiff.mp me).2 (by simp [T,←eq])
  have nbd : b ≠ d := fun eq => (mem_sdiff.mp md).2 (by simp [T,←eq])
  have nbe : b ≠ e := fun eq => (mem_sdiff.mp me).2 (by simp [T,←eq])
  have ncd : c ≠ d := fun eq => (mem_sdiff.mp md).2 (by simp [T,←eq])
  have nce : c ≠ e := fun eq => (mem_sdiff.mp me).2 (by simp [T,←eq])
  have uc : U.card = 5 := by simp [U,nab,nac,nad,nae,nbc,nbd,nbe,ncd,nce,nde]
  obtain ⟨f,g,nfg,rest⟩ := card_eq_two.mp (show (S \ U).card = 2 by
    rw [card_sdiff_of_subset us,n,uc])
  have mf : f ∈ S \ U := by simp [rest]
  have mg : g ∈ S \ U := by simp [rest]
  have hf := (mem_sdiff.mp mf).1
  have hg := (mem_sdiff.mp mg).1
  have naf : a ≠ f := fun eq => (mem_sdiff.mp mf).2 (by simp [U,←eq])
  have nag : a ≠ g := fun eq => (mem_sdiff.mp mg).2 (by simp [U,←eq])
  have nbf : b ≠ f := fun eq => (mem_sdiff.mp mf).2 (by simp [U,←eq])
  have nbg : b ≠ g := fun eq => (mem_sdiff.mp mg).2 (by simp [U,←eq])
  have ncf : c ≠ f := fun eq => (mem_sdiff.mp mf).2 (by simp [U,←eq])
  have ncg : c ≠ g := fun eq => (mem_sdiff.mp mg).2 (by simp [U,←eq])
  have ndf : d ≠ f := fun eq => (mem_sdiff.mp mf).2 (by simp [U,←eq])
  have ndg : d ≠ g := fun eq => (mem_sdiff.mp mg).2 (by simp [U,←eq])
  have nef : e ≠ f := fun eq => (mem_sdiff.mp mf).2 (by simp [U,←eq])
  have neg : e ≠ g := fun eq => (mem_sdiff.mp mg).2 (by simp [U,←eq])
  have eq : S = {a,b,c,d,e,f,g} := by
    calc
      S = U ∪ (S \ U) := (union_sdiff_of_subset us).symm
      _ = _ := by rw [rest]; ext x; simp only [U, mem_union, mem_insert, mem_singleton]; tauto
  have row (x) (hx : x ∈ S) :
      w G x a + (w G x b + (w G x c + (w G x d + (w G x e + (w G x f + w G x g))))) = 4 := by
    have hrow := r x hx
    rw [eq] at hrow
    unfold N at hrow
    rw [card_filter] at hrow
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, not_false_eq_true,
      not_or, nab,nac,nad,nae,naf,nag,nbc,nbd,nbe,nbf,nbg,ncd,nce,ncf,ncg,nde,ndf,ndg,nef,neg,nfg, and_self] at hrow
    exact hrow
  have Ra := row a ha
  rw [show w G a a = 0 by simp [w], show (w G a b) = 1 by simp [w,ab], show (w G a c) = 1 by simp [w,ac]] at Ra
  have Rb := row b hb
  rw [wrev G b a, show w G b b = 0 by simp [w], show (w G a b) = 1 by simp [w,ab], show (w G b c) = 1 by simp [w,bc]] at Rb
  have Rc := row c hc
  rw [wrev G c a, wrev G c b, show w G c c = 0 by simp [w], show (w G a c) = 1 by simp [w,ac], show (w G b c) = 1 by simp [w,bc]] at Rc
  have Rd := row d hd
  rw [wrev G d a, wrev G d b, wrev G d c, show w G d d = 0 by simp [w], show (w G d e) = 0 by simp [w,missing]] at Rd
  have Re := row e he
  rw [wrev G e a, wrev G e b, wrev G e c, wrev G e d, show w G e e = 0 by simp [w], show (w G d e) = 0 by simp [w,missing]] at Re
  have Rf := row f hf
  rw [wrev G f a, wrev G f b, wrev G f c, wrev G f d, wrev G f e, show w G f f = 0 by simp [w]] at Rf
  have Rg := row g hg
  rw [wrev G g a, wrev G g b, wrev G g c, wrev G g d, wrev G g e, wrev G g f, show w G g g = 0 by simp [w]] at Rg
  have total : w G d f + w G d g + w G e f + w G e g + w G f g = 5 := by
    linarith only [Ra,Rb,Rc,Rd,Re,Rf,Rg]
  have bounds : w G d f = 1 ∧ w G d g = 1 ∧ w G e f = 1 ∧ w G e g = 1 ∧ w G f g = 1 := by
    have bdf := wle G d f
    have bdg := wle G d g
    have bef := wle G e f
    have beg := wle G e g
    have bfg := wle G f g
    clear * - total bdf bdg bef beg bfg
    omega
  obtain ⟨df,dg,ef,eg,fg⟩ := bounds
  rw [df,dg] at Rd
  rw [ef,eg] at Re
  rw [df,ef,fg] at Rf
  rw [dg,eg,fg] at Rg
  rcases matchNumbers
    (w G a d) (w G a e) (w G a f) (w G a g)
    (w G b d) (w G b e) (w G b f) (w G b g)
    (w G c d) (w G c e) (w G c f) (w G c g)
    (by linarith only [Ra])
    (by linarith only [Rb])
    (by linarith only [Rc])
    (by linarith only [Rd])
    (by linarith only [Re])
    (by linarith only [Rf])
    (by linarith only [Rg])
    (wle G a d) (wle G a e) (wle G b d) (wle G b e) (wle G c d) (wle G c e)
    with ⟨p1,p2,p3,p4,p5,p6⟩|⟨p1,p2,p3,p4,p5,p6⟩
  · exact pattern a b c d f e g
      ha hb hc hd hf he hg
      nab nac nad naf nae nag nbc nbd nbf nbe nbg ncd ncf nce ncg ndf nde ndg nef.symm nfg neg
      ab ac bc (we df) (we eg) (wo p1) (wo p2) (wo p3) (wo p4) (wo p5) (wo p6)
      (.inr (we dg))
  · exact pattern a b c d g e f
      ha hb hc hd hg he hf
      nab nac nad nag nae naf nbc nbd nbg nbe nbf ncd ncg nce ncf ndg nde ndf neg.symm nfg.symm nef
      ab ac bc (we dg) (we ef) (wo p1) (wo p2) (wo p3) (wo p4) (wo p5) (wo p6)
      (.inr (we df))


lemma eliminate {k : ℕ} (hk : 1 ≤ k) (top : k ≤ 3)
    (ih : Claim k V) (h : Critical (k+1) G S) : False := by
  obtain ⟨v,hv,low⟩ := h.low (by omega)
  let L := N G S v
  have size : k+2 ≤ L.card := h.deg hv
  have localdeg (x) (hx : x ∈ L) : k+1 ≤ (N G L x).card :=
    h.common hv (memN.mp hx).1 (memN.mp hx).2
  have cone (m : Model G L (k+2)) : False :=
    h.no (m.cone (Nsub _ _ _) hv (fun _ hx => (memN.mp hx).2))
  by_cases den : dense k G L
  · exact cone (ih G L (by omega) den)
  have lo := floorMass localdeg
  change L.card < 2*(k+1) at low
  unfold dense at den
  have eq : k = 3 := by
    interval_cases k <;> omega
  subst k
  by_cases big : 6*L.card < mass G L L + 14
  · exact enlarge h ih hv (L:=L) rfl big (by omega)
  have n : L.card = 7 := by omega
  apply cone
  apply seven n
  intro x hx
  have u := localdeg x hx
  by_contra bad
  have st : (∑ _i ∈ L, (4 : ℕ)) < mass G L L :=
    sum_lt_sum localdeg ⟨x,hx,by omega⟩
  rw [sum_const,smul_eq_mul] at st
  omega

lemma inductDense (V : Type) (k : ℕ) (one : 1 ≤ k) (top : k ≤ 4) : Claim k V := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro G S
    generalize he : S.card = n
    intro size many
    revert G S
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro G S he many
      by_contra no
      have cr : Critical (k+1) G S := by
        refine ⟨by omega,many,no,?_⟩
        intro H L lt l d
        exact smaller L.card (by omega) l H L rfl d
      by_cases p : k = 0
      · subst k
        exact triangle cr
      exact eliminate (k:=k) (by omega) (by omega) (ih (by omega) (by omega)) cr

lemma overall (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : 6 ≤ Fintype.card V) (e : 4 * Fintype.card V - 10 < G.edgeFinset.card) :
    HasCompleteMinor G 6 := by
  have counts : mass G univ univ = 2*G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    apply sum_congr rfl
    intro v _
    have eq : N G univ v = G.neighborFinset v := by ext x; simp
    rw [eq,G.card_neighborFinset_eq_degree]
  apply (inductDense V 4 (by decide) (by decide) G univ (by rw [card_univ]; omega) ?_).finish
  unfold dense
  rw [counts,card_univ]
  omega

end DenseMinor

theorem OMA.solution : OMA.R_opg_forcing_a_k_6_minor_R2.H2 :=
  DenseMinor.overall
