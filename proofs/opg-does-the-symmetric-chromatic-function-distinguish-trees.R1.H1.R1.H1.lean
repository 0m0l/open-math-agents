-- Credit: @longvvy
import OMAReductions.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H1_R1

/-!
Evaluate the chromatic symmetric function at (1,2,2,3,0,...). A rooted tree
stores one value per possible root colour, with the equal middle entries
stored only once. Joining two trees then takes three multiplications.

We enumerate branch multisets at a centroid, using unordered pairs of rooted
trees for an edge splitting the tree into equal halves. The finite computation
checks injectivity of the evaluation on each resulting list.
-/

open OMA.S_opg_does_the_symmetric_chromatic_function_distinguish_trees

namespace W35

inductive Tr where
  | tip
  | add (a b : Tr)

open Tr

def sz : Tr → Nat
  | tip => 1
  | add a b => sz a + sz b

structure Val where
  x : Nat
  y : Nat
  z : Nat

def comb (a b : Val) : Val :=
  ⟨a.x * (b.y+b.y+b.z), a.y * (b.x+b.y+b.z), a.z * (b.x+b.y+b.y)⟩

def val : Tr → Val
  | tip => ⟨1,2,3⟩
  | add a b => comb (val a) (val b)

def key (t : Tr) : Nat :=
  let a := val t
  a.x + a.y + a.y + a.z

def scan (f : Nat → List Tr → List Tr) (n : Nat) : List Tr → List Tr
  | [] => []
  | b :: bs =>
    bif Nat.ble (sz b) n then
      (f (n - sz b) (b :: bs)).map (fun a => add a b) ++ scan f n bs
    else []

def gen : Nat → Nat → List Tr → List Tr
  | 0, _, _ => []
  | k+1, n, l => bif Nat.beq n 0 then [tip] else scan (gen k) n l

def bank : Nat → List Tr
  | 0 => []
  | k+1 => bank k ++ gen (k+1) k (bank k)

def pairs : List Tr → List Tr
  | [] => []
  | b :: bs => ((b::bs).map fun a => add a b) ++ pairs bs

def allTrees (n : Nat) : List Tr :=
  let l := bank ((n-1)/2)
  gen n (n-1) l ++ (bif Nat.beq (n%2) 0 then pairs (gen n (n/2-1) l) else [])

def slot (q w x : Nat) := x % q + ((w >>> (16 * (x % 1009))) % 65536)

def tick (q w s : Nat) (a : Tr) :=
  let b := 1 <<< (1 + slot q w (key a))
  bif Nat.beq (s &&& b) 0 then s ||| b else 0

def verify (q w : Nat) (l : List Tr) :=
  Nat.beq ((l.foldl (tick q w) 1) &&& 1) 1

def Unique (l : List Tr) := ∀ a ∈ l, ∀ b ∈ l, key a = key b → a = b

theorem test_sound (q w : Nat) (l : List Tr) (s : Nat)
    (h : (l.foldl (tick q w) s).testBit 0 = true) :
    s.testBit 0 = true ∧ (∀ a ∈ l, s.testBit (1 + slot q w (key a)) = false) ∧ Unique l := by
  induction l generalizing s with
  | nil => exact ⟨h, by simp, by simp [Unique]⟩
  | cons a l ih =>
    rw [List.foldl_cons] at h
    obtain ⟨ht, hm, hu⟩ := ih _ h
    unfold tick at ht hm
    simp only [Bool.cond_eq_ite, Nat.beq_eq] at ht hm
    split at ht <;> rename_i he
    · rw [if_pos he] at hm
      have hh := congrArg (fun x : Nat => x.testBit (1 + slot q w (key a))) he
      simp [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_zero] at hh
      simp [Nat.testBit_or, Nat.testBit_shiftLeft] at ht hm
      refine ⟨by simpa using ht, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hh
        · exact (hm _ hx).1
      · have hn : ∀ x ∈ l, key a ≠ key x := by
          intro x hx e
          have hb := (hm x hx).2
          simp [e, Nat.testBit_zero] at hb
        intro x hx y hy e
        rcases List.mem_cons.mp hx with rfl|hx' <;> rcases List.mem_cons.mp hy with rfl|hy
        · rfl
        · exact (hn _ hy e).elim
        · exact (hn _ hx' e.symm).elim
        · exact hu _ hx' _ hy e
    · contradiction

theorem checked (q w : Nat) (l : List Tr) (h : verify q w l = true) : Unique l := by
  rw [verify, Nat.beq_eq] at h
  have hh := congrArg (fun x : Nat => x.testBit 0) h
  simp only [Nat.testBit_and, show Nat.testBit 1 0 = true by rfl, Bool.and_true] at hh
  exact (test_sound _ _ _ _ hh).2.2

theorem positive (a : Tr) : 0 < sz a := by
  induction a <;> simp [sz]
  omega

theorem gen_size (k n : Nat) (l : List Tr) (a : Tr) (h : a ∈ gen k n l) : sz a = n+1 := by
  induction k generalizing n l a with
  | zero => simp [gen] at h
  | succ k ih =>
    simp only [gen, Bool.cond_eq_ite, Nat.beq_eq] at h
    split at h
    · simp at h
      subst a
      simp_all [sz]
    induction l with
    | nil => simp [scan] at h
    | cons b bs ib =>
      simp only [scan, Bool.cond_eq_ite, Nat.ble_eq] at h
      split at h
      · rcases List.mem_append.mp h with h|h
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
          rw [sz, ih _ _ _ hx]
          omega
        · exact ib h
      · simp at h

def Ordered (l : List Tr) := l.Pairwise fun a b => sz a ≤ sz b

theorem sorted_bank (k : Nat) : Ordered (bank k) ∧ ∀ a ∈ bank k, sz a ≤ k := by
  induction k with
  | zero => simp [bank, Ordered]
  | succ k ih =>
    rw [bank]
    constructor
    · refine List.pairwise_append.mpr ⟨ih.1, ?_, ?_⟩
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj _
        rw [gen_size _ _ _ _ (List.getElem_mem hi), gen_size _ _ _ _ (List.getElem_mem hj)]
      · intro a ha b hb
        rw [gen_size _ _ _ _ hb]
        exact Nat.le_succ_of_le (ih.2 _ ha)
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact Nat.le_succ_of_le (ih.2 _ ha)
      · exact Nat.le_of_eq (gen_size _ _ _ _ ha)

theorem pair_cover {l : List Tr} {a b : Tr} (ha : a ∈ l) (hb : b ∈ l) :
    add a b ∈ pairs l ∨ add b a ∈ pairs l := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [pairs, List.mem_append, List.mem_append]
    rcases List.mem_cons.mp ha with rfl|h
    · exact .inr (.inl (List.mem_map.mpr ⟨_,hb,rfl⟩))
    rcases List.mem_cons.mp hb with rfl|h'
    · exact .inl (.inl (List.mem_map.mpr ⟨_,ha,rfl⟩))
    exact (ih h h').imp Or.inr Or.inr

open Finset SimpleGraph
open scoped Classical

/- A construction witnesses both edges and nonedges across each split. -/
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T U : Finset V} {r s v : V} {a b c : Tr}

inductive Build (G : SimpleGraph V) : Finset V → V → Tr → Prop
  | leaf (r : V) : Build G {r} r tip
  | link {S T : Finset V} {r s : V} {a b : Tr} :
    Build G S r a → Build G T s b → Disjoint S T →
    (∀ x ∈ S, ∀ y ∈ T, G.Adj x y ↔ x = r ∧ y = s) →
    Build G (S ∪ T) r (add a b)

theorem Build.root (h : Build G S r a) : r ∈ S := by
  induction h with
  | leaf => simp
  | link _ _ _ _ ih _ => exact mem_union_left _ ih

theorem Build.size (h : Build G S r a) : sz a = S.card := by
  induction h with
  | leaf => simp [sz]
  | link _ _ hd _ ih ij => rw [sz, ih, ij, card_union_of_disjoint hd]

theorem Build.flip (h : Build G S r (add a b)) :
    ∃ s, Build G S s (add b a) := by
  cases h with
  | @link A B r s a b ha hb hd he =>
    rw [union_comm]
    exact ⟨s,.link hb ha hd.symm fun x hx y hy => by rw [adj_comm, he y hy x hx, and_comm]⟩

theorem Build.swap (h : Build G S r (add (add a b) c)) :
    Build G S r (add (add a c) b) := by
  cases h with
  | link hab hc hd he =>
    cases hab with
    | @link A B _ s _ _ ha hb hd' he' =>
      rw [disjoint_union_left] at hd
      rw [union_right_comm]
      refine .link (.link ha hc hd.1 fun x hx => he x (mem_union_left _ hx)) hb
        (disjoint_union_left.mpr ⟨hd', hd.2.symm⟩) ?_
      intro x hx y hy
      rcases mem_union.mp hx with hx|hx
      · exact he' x hx y hy
      · rw [adj_comm, he y (mem_union_right _ hy) x hx]
        have h1 : y ≠ r := by rintro rfl; exact disjoint_left.mp hd' ha.root hy
        have h2 : x ≠ r := by rintro rfl; exact disjoint_left.mp hd.1 ha.root hx
        simp [h1,h2]

theorem Build.grow (h : Build G S r a) {u : V} (hu : u ∈ S) (hv : v ∉ S)
    (he : ∀ x ∈ S, G.Adj x v ↔ x = u) : ∃ t, Build G (insert v S) r t := by
  induction h with
  | leaf r =>
    simp only [mem_singleton] at hu
    subst u
    rw [← singleton_union, union_comm]
    refine ⟨_,.link (.leaf r) (.leaf v) (by simpa [eq_comm] using hv) ?_⟩
    intro x hx y hy
    rw [mem_singleton.mp hy, he x hx]
    simp
  | @link A B r s a b ha hb hd hc ia ib =>
    simp only [mem_union, not_or] at hv
    rcases mem_union.mp hu with h|h
    · obtain ⟨t,ht⟩ := ia h hv.1 fun x hx => he x (mem_union_left _ hx)
      rw [← insert_union]
      refine ⟨_,.link ht hb (disjoint_insert_left.mpr ⟨hv.2,hd⟩) ?_⟩
      intro x hx y hy
      rcases mem_insert.mp hx with rfl|hx
      · rw [adj_comm, he y (mem_union_right _ hy)]
        have hn : y ≠ u := by rintro rfl; exact disjoint_left.mp hd h hy
        have hm : x ≠ r := by rintro rfl; exact hv.1 ha.root
        simp [hn,hm]
      · exact hc x hx y hy
    · obtain ⟨t,ht⟩ := ib h hv.2 fun x hx => he x (mem_union_right _ hx)
      rw [← union_insert]
      refine ⟨_,.link ha ht (disjoint_insert_right.mpr ⟨hv.1,hd⟩) ?_⟩
      intro x hx y hy
      rcases mem_insert.mp hy with rfl|hy
      · rw [he x (mem_union_left _ hx)]
        have hn : x ≠ u := by rintro rfl; exact disjoint_left.mp hd hx h
        have hm : y ≠ s := by rintro rfl; exact hv.2 hb.root
        simp [hn,hm]
      · exact hc x hx y hy

theorem build_aux (G : SimpleGraph V) (n : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W)
    (h : H.IsTree) (hn : Fintype.card W = n) (e : W ↪ V)
    (he : ∀ x y, G.Adj (e x) (e y) ↔ H.Adj x y) :
    ∃ r t, Build G (univ.image e) r t := by
  induction n using Nat.strong_induction_on generalizing W with
  | h n ih =>
    cases subsingleton_or_nontrivial W with
    | inl hsub =>
      obtain ⟨w⟩ := h.connected.nonempty
      have : univ.image e = {e w} := by
        ext x
        simp only [mem_image, mem_univ, true_and, mem_singleton]
        exact ⟨fun ⟨y,hy⟩ => hy ▸ congrArg e (Subsingleton.elim y w), fun hx => ⟨w,hx.symm⟩⟩
      rw [this]
      exact ⟨_,_,.leaf _⟩
    | inr hnt =>
      obtain ⟨v,hv⟩ := h.exists_vert_degree_one_of_nontrivial
      obtain ⟨u,hu,huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      let A : Set W := {v}ᶜ
      let f : A ↪ V := ⟨fun x => e x.val, fun _ _ hh => Subtype.ext (e.injective hh)⟩
      have ht : (H.induce A).IsTree :=
        ⟨h.connected.induce_compl_singleton_of_degree_eq_one hv, h.isAcyclic.induce A⟩
      have hl : Fintype.card A < n := hn ▸ Fintype.card_subtype_lt (x := v) (by simp [A])
      obtain ⟨r,t,hb⟩ := ih _ hl A _ ht rfl f fun x y => he x y
      have hm : e u ∈ univ.image f := mem_image.mpr ⟨⟨u,hu.ne.symm⟩,mem_univ _,rfl⟩
      have hx : e v ∉ univ.image f := by
        intro hx
        obtain ⟨x,_,hx⟩ := mem_image.mp hx
        exact x.property (e.injective hx)
      have hj : ∀ x ∈ univ.image f, G.Adj x (e v) ↔ x = e u := by
        intro x hx
        obtain ⟨y,_,rfl⟩ := mem_image.mp hx
        change G.Adj (e y.val) (e v) ↔ e y.val = e u
        rw [he,adj_comm, e.injective.eq_iff]
        exact ⟨huniq _, fun h => h.symm ▸ hu⟩
      have eq : univ.image e = insert (e v) (univ.image f) := by
        ext x
        simp only [mem_insert, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨y,rfl⟩
          by_cases hy : y = v
          · exact .inl (congrArg e hy)
          · exact .inr ⟨⟨y,hy⟩,rfl⟩
        · rintro (rfl|⟨y,rfl⟩)
          · exact ⟨v,rfl⟩
          · exact ⟨y.val,rfl⟩
      rw [eq]
      exact ⟨r,hb.grow hm hx hj⟩

theorem build [Fintype V] (h : G.IsTree) : ∃ r t, Build G univ r t := by
  simpa [show (⇑(Function.Embedding.refl V)) = id from rfl] using build_aux G _ V _ h rfl (Function.Embedding.refl V) (fun _ _ => Iff.rfl)

/- Reorder branches, choose a centroid, and prove coverage. -/
def Fits (P : Tr → Prop) : Tr → Prop
  | tip => True
  | add a b => Fits P a ∧ P b

theorem small (a : Tr) (n : Nat) (h : sz a ≤ n+1) : Fits (fun b => sz b ≤ n) a := by
  induction a with
  | tip => trivial
  | add a b ih _ =>
    rw [sz] at h
    have := positive a
    exact ⟨ih (by omega), by omega⟩

theorem expose (h : Build G S r a) (P Q : Tr → Prop) (hp : Fits P a) (hq : ¬ Fits Q a) :
    ∃ x y, Build G S r (add x y) ∧ Fits P x ∧ P y ∧ ¬ Q y := by
  induction a generalizing S with
  | tip => exact (hq trivial).elim
  | add a b ih _ =>
    rw [Fits] at hp hq
    by_cases hb : Q b
    · cases h with
      | link ha hc hd he =>
        obtain ⟨x,y,hx,hp',hy,hn⟩ := ih ha hp.1 fun ht => hq ⟨ht,hb⟩
        exact ⟨add x b,y,(Build.link hx hc hd he).swap,⟨hp',hp.2⟩,hy,hn⟩
    · exact ⟨a,b,h,hp.1,hp.2,hb⟩

theorem generate (k : Nat) (l : List Tr) (hl : Ordered l) (h : Build G S r a)
    (hp : Fits (fun x => x ∈ l) a) (hk : sz a ≤ k) :
    ∃ t ∈ gen k (sz a - 1) l, Build G S r t := by
  induction k generalizing l S a with
  | zero => have := positive a; omega
  | succ k ih =>
    by_cases ht : a = tip
    · subst a
      exact ⟨tip, by simp [gen,sz],h⟩
    have hn : sz a - 1 ≠ 0 := by
      cases a with
      | tip => contradiction
      | add x y => rw [sz]; have := positive x; have := positive y; omega
    simp only [gen,Bool.cond_eq_ite,Nat.beq_eq,if_neg hn]
    induction l with
    | nil =>
      cases a with
      | tip => contradiction
      | add x y => simp [Fits] at hp
    | cons b bs ib =>
      obtain ⟨hle,hs⟩ := List.pairwise_cons.mp hl
      have hb : sz b ≤ sz a - 1 := by
        cases a with
        | tip => contradiction
        | add x y =>
          rw [Fits] at hp
          have hy : sz b ≤ sz y := by
            rcases List.mem_cons.mp hp.2 with rfl|hy
            · exact le_rfl
            · exact hle _ hy
          rw [sz]
          have := positive x
          omega
      simp only [scan,Bool.cond_eq_ite,Nat.ble_eq,if_pos hb]
      by_cases hu : Fits (fun x => x ∈ bs) a
      · obtain ⟨t,hm,hh⟩ := ib hs hu
        exact ⟨t,List.mem_append_right _ hm,hh⟩
      obtain ⟨x,y,hx,hp',hy,hn'⟩ := expose h _ _ hp hu
      have eq := hx.size.trans h.size.symm
      rw [sz] at eq
      have ey : y = b := (List.mem_cons.mp hy).resolve_right hn'
      subst y
      cases hx with
      | link hx hy hd he =>
        have := positive b
        have := positive x
        obtain ⟨t,hm,hh⟩ := ih _ hl hx hp' (by omega)
        rw [show sz a - 1 - sz b = sz x - 1 by omega]
        exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨t,hm,rfl⟩),.link hh hy hd he⟩

theorem replaceBranches (n : ℕ) (h : Build G S r a) (hp : Fits (fun b => sz b ≤ n) a)
    (ih : ∀ {T : Finset V} {s b}, Build G T s b → sz b ≤ n →
      ∃ t ∈ bank n, Build G T s t) :
    ∃ t, Build G S r t ∧ Fits (fun b => b ∈ bank n) t := by
  induction h with
  | leaf => exact ⟨_,.leaf _,trivial⟩
  | link ha hb hd he ia _ =>
    rw [Fits] at hp
    obtain ⟨t,ht,hp'⟩ := ia hp.1
    obtain ⟨u,hu,hb'⟩ := ih hb hp.2
    exact ⟨_,.link ht hb' hd he,⟨hp',hu⟩⟩

theorem inBank (n : Nat) (h : Build G S r a) (hn : sz a ≤ n) :
    ∃ t ∈ bank n, Build G S r t := by
  induction n generalizing S r a with
  | zero => have := positive a; omega
  | succ n ih =>
    rw [bank]
    by_cases he : sz a ≤ n
    · obtain ⟨t,ht,hb⟩ := ih h he
      exact ⟨t,List.mem_append_left _ ht,hb⟩
    obtain ⟨u,hu,hp⟩ := replaceBranches n h (small _ _ hn) (fun hb hh => ih hb hh)
    have eq := hu.size.trans h.size.symm
    obtain ⟨t,ht,hb⟩ := generate (n+1) _ (sorted_bank n).1 hu hp (by omega)
    rw [show sz u - 1 = n by omega] at ht
    exact ⟨t,List.mem_append_right _ ht,hb⟩

theorem bounded (n k : Nat) (h : Build G S r a) (hp : Fits (fun b => sz b ≤ n) a)
    (hk : sz a ≤ k) :
    ∃ t ∈ gen k (sz a - 1) (bank n), Build G S r t := by
  obtain ⟨u,hu,hp'⟩ := replaceBranches n h hp (fun hb hh => inBank n hb hh)
  have eq := hu.size.trans h.size.symm
  rw [← eq]
  exact generate k _ (sorted_bank n).1 hu hp' (eq ▸ hk)

theorem central (h : Build G S r a) : ∃ s t, Build G S s t ∧
    Fits (fun b => sz b ≤ S.card / 2) t := by
  let P := fun n => ∃ s t, Build G S s t ∧ Fits (fun b => sz b ≤ n) t
  have ex : ∃ n, P n := ⟨sz a,r,a,h,small _ _ (Nat.le_succ _)⟩
  obtain ⟨s,t,ht,hp⟩ := Nat.find_spec ex
  refine ⟨s,t,ht,?_⟩
  by_contra hn
  obtain ⟨x,y,hx,_,hy,hy'⟩ := expose ht _ _ hp hn
  have hs := hx.size
  rw [sz] at hs
  obtain ⟨v,hv⟩ := hx.flip
  have hle := Nat.find_min' ex (m := sz y - 1) ⟨v,_,hv,
    small _ _ (by omega), by omega⟩
  omega

theorem half (n : ℕ) (h : Build G S r (add a b)) (ha : sz a = n/2) (hb : sz b = n/2)
    (hn : 8 ≤ n) (he : n%2 = 0) : ∃ s t, Build G S s t ∧ t ∈ allTrees n := by
  cases h with
  | link h1 h2 hd hc =>
    obtain ⟨x,hx,hx'⟩ := bounded ((n-1)/2) n h1 (small _ _ (by omega)) (by omega)
    obtain ⟨y,hy,hy'⟩ := bounded ((n-1)/2) n h2 (small _ _ (by omega)) (by omega)
    rw [ha] at hx
    rw [hb] at hy
    simp only [allTrees,Bool.cond_eq_ite,Nat.beq_eq,if_pos he]
    have hh := Build.link hx' hy' hd hc
    rcases pair_cover hx hy with hm|hm
    · exact ⟨_,_,hh,List.mem_append_right _ hm⟩
    · obtain ⟨s,hs⟩ := hh.flip
      exact ⟨_,_,hs,List.mem_append_right _ hm⟩

theorem cover [Fintype V] (h : G.IsTree) (n : ℕ) (hn : Fintype.card V = n) (hl : 8 ≤ n) :
    ∃ r t, Build G univ r t ∧ t ∈ allTrees n := by
  obtain ⟨r,a,ha⟩ := build h
  obtain ⟨s,t,ht,hp⟩ := central ha
  rw [card_univ,hn] at hp
  have hs := ht.size
  rw [card_univ,hn] at hs
  by_cases hu : Fits (fun b => sz b ≤ (n-1)/2) t
  · obtain ⟨u,hm,hb⟩ := bounded ((n-1)/2) n ht hu hs.le
    rw [hs] at hm
    exact ⟨_,_,hb,List.mem_append_left _ hm⟩
  obtain ⟨x,y,hx,_,hy,hy'⟩ := expose ht _ _ hp hu
  have he := hx.size
  rw [sz,card_univ,hn] at he
  exact half n hx (by omega) (by omega) hl (by omega)

/- Equal constructions induce isomorphic graphs. -/
def full (V : Type) [Fintype V] : (univ : Finset V) ≃ V :=
  ⟨Subtype.val, fun x => ⟨x,mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩

theorem same {L : Finset W} {u : W} (ha : Build G S r a) (hb : Build H L u a) :
    ∃ e : S ≃ L, (∀ x, (e x).val = u ↔ x.val = r) ∧
      ∀ x y, H.Adj (e x).val (e y).val ↔ G.Adj x.val y.val := by
  induction ha generalizing L u with
  | leaf r =>
    cases hb
    let e : ({r} : Finset V) ≃ ({u} : Finset W) :=
      ⟨fun _ => ⟨u,mem_singleton_self _⟩,fun _ => ⟨r,mem_singleton_self _⟩,
       fun x => Subtype.ext (mem_singleton.mp x.property).symm,
       fun x => Subtype.ext (mem_singleton.mp x.property).symm⟩
    refine ⟨e, fun x => iff_of_true rfl (mem_singleton.mp x.property), fun x y => ?_⟩
    change H.Adj u u ↔ _
    rw [mem_singleton.mp x.property, mem_singleton.mp y.property]
    simp
  | @link A B r s a b ha hb' hd he ia ib =>
    cases hb with
    | @link C D _ v _ _ hc hd' hdis hc' =>
      obtain ⟨f,hf,hf'⟩ := ia hc
      obtain ⟨g,hg,hg'⟩ := ib hd'
      let p := Equiv.Finset.union A B hd
      let q := Equiv.Finset.union C D hdis
      let e := p.symm.trans ((Equiv.sumCongr f g).trans q)
      have el (x : A) : (e (p (.inl x))).val = (f x).val := by
        simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
      have er (x : B) : (e (p (.inr x))).val = (g x).val := by
        simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
      have cross (x : A) (y : B) : H.Adj (f x).val (g y).val ↔ G.Adj x.val y.val := by
        rw [hc' _ (f x).property _ (g y).property, he _ x.property _ y.property, hf, hg]
      refine ⟨e,?_,?_⟩
      · intro x
        obtain ⟨x,rfl⟩ := p.surjective x
        cases x with
        | inl x => rw [el]; exact hf x
        | inr x =>
          rw [er]
          exact iff_of_false
            (fun h => disjoint_left.mp hdis (h.symm ▸ hc.root) (g x).property)
            (fun h => disjoint_left.mp hd (h.symm ▸ ha.root) x.property)
      · intro x y
        obtain ⟨x,rfl⟩ := p.surjective x
        obtain ⟨y,rfl⟩ := p.surjective y
        cases x <;> cases y <;> simp only [el,er]
        · exact hf' _ _
        · exact cross _ _
        · rw [H.adj_comm, G.adj_comm]; exact cross _ _
        · exact hg' _ _

theorem iso [Fintype V] [Fintype W] {u : W} (ha : Build G univ r a)
    (hb : Build H univ u a) : Nonempty (G ≃g H) := by
  obtain ⟨e,_,he⟩ := same ha hb
  exact ⟨⟨(full V).symm.trans (e.trans (full W)),fun {x y} => he ((full V).symm x) ((full V).symm y)⟩⟩

/- Factor the sum over proper colourings across a joining edge. -/
abbrev Col := Fin 4

def wt (i : Col) : ℕ := if i = 0 then 1 else if i = 3 then 3 else 2

def Good (G : SimpleGraph V) (e : W → V) (f : W → Col) :=
  ∀ x y, G.Adj (e x) (e y) → f x ≠ f y

noncomputable def term [Fintype W] (G : SimpleGraph V) (e : W → V) (x : W)
    (i : Col) (f : W → Col) : ℕ :=
  if Good G e f ∧ f x = i then ∏ y, wt (f y) else 0

noncomputable def Z [Fintype W] [DecidableEq W] (G : SimpleGraph V) (e : W → V) (x : W) (i : Col) :=
  ∑ f : W → Col, term G e x i f

theorem sumTerm [Fintype W] [DecidableEq W] (G : SimpleGraph V) (e : W → V) (x : W)
    (f : W → Col) (i : Col) :
    (∑ j : Col, if i = j then 0 else term G e x j f) =
      if Good G e f ∧ i ≠ f x then ∏ y, wt (f y) else 0 := by
  rw [sum_eq_single (f x)]
  · by_cases hi : i = f x <;> simp [term,hi]
  · intro j _ hj
    simp [term,Ne.symm hj]
  · simp

noncomputable def splitCol (hd : Disjoint S T) :
    ((S ∪ T : Finset V) → Col) ≃ (S → Col) × (T → Col) :=
  (Equiv.arrowCongr (Equiv.Finset.union S T hd).symm (Equiv.refl Col)).trans
    (Equiv.sumArrowEquivProdArrow S T Col)

theorem properLink (hd : Disjoint S T)
    (he : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y ↔ x = r ∧ y = s)
    (x : S) (hx : x.val = r) (y : T) (hy : y.val = s)
    (f : (S ∪ T : Finset V) → Col) :
    Good G Subtype.val f ↔ Good G Subtype.val (splitCol hd f).1 ∧
      Good G Subtype.val (splitCol hd f).2 ∧ (splitCol hd f).1 x ≠ (splitCol hd f).2 y := by
  subst r s
  let p := Equiv.Finset.union S T hd
  constructor
  · intro h
    exact ⟨fun a b => h (p (.inl a)) (p (.inl b)), fun a b => h (p (.inr a)) (p (.inr b)),
      h (p (.inl x)) (p (.inr y)) ((he _ x.property _ y.property).mpr ⟨rfl,rfl⟩)⟩
  · rintro ⟨hl,hr,hn⟩ a b
    have cross (c : S) (d : T) (h : G.Adj c.val d.val) :
        f (p (.inl c)) ≠ f (p (.inr d)) := by
      obtain ⟨h1,h2⟩ := (he _ c.property _ d.property).mp h
      rw [show c = x from Subtype.ext h1,show d = y from Subtype.ext h2]
      exact hn
    obtain ⟨a,rfl⟩ := p.surjective a
    obtain ⟨b,rfl⟩ := p.surjective b
    cases a <;> cases b <;> intro h
    · exact hl _ _ h
    · exact cross _ _ h
    · exact (cross _ _ h.symm).symm
    · exact hr _ _ h

theorem linkZ (hd : Disjoint S T)
    (he : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y ↔ x = r ∧ y = s)
    (hr : r ∈ S) (hs : s ∈ T) (i : Col) :
    Z G Subtype.val (⟨r,mem_union_left T hr⟩ : ↥(S ∪ T : Finset V)) i =
    Z G Subtype.val (⟨r,hr⟩ : S) i *
      ∑ j : Col, if i = j then 0 else Z G Subtype.val (⟨s,hs⟩ : T) j := by
  let x : S := ⟨r,hr⟩
  let y : T := ⟨s,hs⟩
  let p := Equiv.Finset.union S T hd
  let B := fun g : T → Col => if Good G Subtype.val g ∧ i ≠ g y then ∏ u, wt (g u) else 0
  have hB : (∑ j : Col, if i = j then 0 else Z G Subtype.val y j) = ∑ g : T → Col, B g := by
    simp only [B, ← sumTerm G Subtype.val y]
    conv_rhs => rw [sum_comm]
    exact Fintype.sum_congr _ _ fun j => by by_cases hj : i = j <;> simp [hj,Z]
  rw [hB]
  unfold Z
  rw [sum_mul]
  simp only [mul_sum]
  let F := fun fg : (S → Col) × (T → Col) => term G Subtype.val x i fg.1 * B fg.2
  refine Eq.trans ?_ (Fintype.sum_prod_type F)
  unfold F
  apply Fintype.sum_equiv (splitCol hd)
  intro f
  have hp : (∏ u, wt (f u)) =
      (∏ u, wt ((splitCol hd f).1 u)) * ∏ u, wt ((splitCol hd f).2 u) := by
    rw [← Equiv.prod_comp p (fun u => wt (f u)),Fintype.prod_sum_type]
    rfl
  have hx : f ⟨r,mem_union_left T hr⟩ = (splitCol hd f).1 x := rfl
  simp only [term,B,properLink hd he x rfl y rfl f,hp,hx]
  by_cases h : (splitCol hd f).1 x = i
  · simp [h,← ite_and,and_left_comm,and_comm]
  · simp [h]

theorem leafZ (G : SimpleGraph V) (r : V) (i : Col) :
    Z G Subtype.val (⟨r,mem_singleton_self _⟩ : ↥({r} : Finset V)) i = wt i := by
  let A := ({r} : Finset V)
  let x : A := ⟨r,mem_singleton_self _⟩
  let _ : _root_.Unique A := ⟨⟨x⟩, fun y => Subtype.ext (mem_singleton.mp y.property)⟩
  unfold Z
  rw [sum_eq_single (fun _ => i)]
  · have hg : Good G Subtype.val (fun _ : A => i) := by
      intro u v h
      exact (G.loopless.irrefl _ (Subsingleton.elim v u ▸ h)).elim
    rw [term,if_pos ⟨hg,rfl⟩]
    exact Fintype.prod_unique (fun _ : A => wt i)
  · intro f _ hf
    have he : f x ≠ i := fun eq => hf (funext fun y => (congrArg f (Subsingleton.elim y x)).trans eq)
    exact if_neg fun h => he h.2
  · simp

def component (v : Val) (i : Col) := if i = 0 then v.x else if i = 3 then v.z else v.y

theorem sum4 (f : Col → ℕ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [show (univ : Finset Col) = {0,1,2,3} by decide]
  simp [add_assoc]

theorem dp (h : Build G S r a) (i : Col) :
    Z G Subtype.val (⟨r,h.root⟩ : S) i = component (val a) i := by
  induction h generalizing i with
  | leaf =>
    rw [leafZ]
    rfl
  | link ha hb hd he ia ib =>
    rw [linkZ hd he ha.root hb.root,ia,sum4]
    simp only [ib,val,comb]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      revert i
      decide
    rcases hi with rfl|rfl|rfl|rfl <;> simp [component]

/- Group the weighted sum by the colour multiplicities in the statement. -/
variable [Fintype V] [Fintype W]

noncomputable def freq (f : V → Col) : ℕ →₀ ℕ where
  toFun i := (univ.filter fun x => (f x).val = i).card
  support := (range 4).filter fun i => ∃ x, (f x).val = i
  mem_support_toFun i := by
    simp only [mem_filter,mem_range,← Nat.pos_iff_ne_zero,card_pos,Finset.Nonempty,mem_univ,true_and]
    exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨x,rfl⟩ := h; exact (f x).isLt,h⟩⟩

def Short (d : ℕ →₀ ℕ) := ∀ i, 4 ≤ i → d i = 0

theorem short_freq (f : V → Col) : Short (freq f) := by
  intro i hi
  change (univ.filter fun x => (f x).val = i).card = 0
  apply card_eq_zero.mpr
  exact filter_false_of_mem (fun x _ => Nat.ne_of_lt (lt_of_lt_of_le (f x).isLt hi))

noncomputable def goodSet (G : SimpleGraph V) :=
  univ.filter fun f : V → Col => Good G id f

theorem fibers (G : SimpleGraph V) (d : ℕ →₀ ℕ) (hd : Short d) :
    ((goodSet G).filter fun f => freq f = d).card = chromSymCoeff G d := by
  rw [← Set.ncard_coe_finset,chromSymCoeff]
  apply Set.ncard_congr (fun f _ x => (f x).val)
  · intro f hf
    simp only [goodSet,mem_coe,mem_filter,mem_univ,true_and] at hf
    refine ⟨fun x y h e => hf.1 x y h (Fin.ext e), ?_⟩
    rw [← hf.2]
    exact fun _ => rfl
  · intro f g _ _ e
    exact funext fun x => Fin.ext (congrFun e x)
  · rintro g ⟨hg,hc⟩
    have hlt (x : V) : g x < 4 := by
      by_contra! h
      have he := (hc (g x)).trans (hd _ h)
      have hp : 0 < (univ.filter fun v => g v = g x).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ x,rfl⟩⟩
      exact hp.ne' he
    let f := fun x => (⟨g x,hlt x⟩ : Col)
    refine ⟨f,?_,rfl⟩
    simp only [goodSet,mem_coe,mem_filter,mem_univ,true_and]
    exact ⟨fun x y h e => hg x y h (congrArg Fin.val e),Finsupp.ext hc⟩

def monoWt (d : ℕ →₀ ℕ) := ∏ i : Col, wt i ^ d i.val

theorem factor (f : V → Col) : (∏ x, wt (f x)) = monoWt (freq f) := by
  rw [← prod_fiberwise univ f (fun x => wt (f x))]
  apply Fintype.prod_congr
  intro i
  change _ = wt i ^ (univ.filter fun x => (f x).val = i.val).card
  simp only [Fin.val_inj]
  rw [← prod_const]
  exact prod_congr rfl fun x hx => congrArg wt (mem_filter.mp hx).2

noncomputable def total (G : SimpleGraph V) :=
  ∑ f ∈ goodSet G, ∏ x, wt (f x)

theorem expand (G : SimpleGraph V) (D : Finset (ℕ →₀ ℕ))
    (hm : ∀ f ∈ goodSet G, freq f ∈ D) (hs : ∀ d ∈ D, Short d) :
    total G = ∑ d ∈ D, chromSymCoeff G d * monoWt d := by
  rw [total,← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun d hd => ?_
  rw [← fibers G d (hs d hd), ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun f hf => (factor f).trans (congrArg monoWt (mem_filter.mp hf).2)

theorem invariant (h : ∀ d, chromSymCoeff G d = chromSymCoeff H d) : total G = total H := by
  let D := (goodSet G).image freq ∪ (goodSet H).image freq
  have hs : ∀ d ∈ D, Short d := by
    intro d hd
    rcases mem_union.mp hd with hx|hx <;> obtain ⟨x,_,rfl⟩ := mem_image.mp hx <;> exact short_freq _
  rw [expand G D (fun _ hx => mem_union_left _ (mem_image_of_mem _ hx)) hs,
      expand H D (fun _ hx => mem_union_right _ (mem_image_of_mem _ hx)) hs]
  simp only [h]

theorem evalKey (h : Build G univ r a) : key a = total G := by
  let x : (univ : Finset V) := ⟨r,h.root⟩
  have eq : (∑ i : Col, Z G Subtype.val x i) = key a := by
    rw [sum4]
    simp only [x,dp h]
    rfl
  rw [← eq,total,goodSet,sum_filter]
  unfold Z
  rw [sum_comm]
  symm
  let e := Equiv.arrowCongr (full V).symm (Equiv.refl Col)
  apply Fintype.sum_equiv e
  intro f
  have hg : Good G Subtype.val (e f) ↔ Good G id f :=
    ⟨fun hh u v => hh ((full V).symm u) ((full V).symm v),fun hh u v => hh u.val v.val⟩
  rw [sum_eq_single (e f x)]
  · have hp : (∏ u, wt (e f u)) = ∏ v, wt (f v) := Equiv.prod_comp (full V) (fun u => wt (f u))
    simp only [term,hg,hp,and_true]
  · intro i _ hi
    exact if_neg fun hh => hi hh.2.symm
  · simp

/- Each hexadecimal integer packs 1009 displacements in 16-bit fields.
The kernel checks the bit set for collisions, so no correctness assumption
about the choice of these displacements is needed. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check8 : Unique (allTrees 8) :=
  checked 15001 0x0 (allTrees 8) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check9 : Unique (allTrees 9) :=
  checked 15001 0x0 (allTrees 9) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check10 : Unique (allTrees 10) :=
  checked 15001 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (allTrees 10) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check11 : Unique (allTrees 11) :=
  checked 15001 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (allTrees 11) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check12 : Unique (allTrees 12) :=
  checked 15001 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (allTrees 12) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check13 : Unique (allTrees 13) :=
  checked 15001 0x10000000000000000000000000000000000000000000000000000000000010000000000010001000100000000000000000000000000000000000000000000000000000000000000010000000000000000000100000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000001000000010000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000002000000000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000001000000000000000000010000000100000000000200000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000020000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000001000000000000000000000000000000000000000000000000000000000001000000000000000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000100000000000000000000000100000001000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000001000000000001000000000000000000000000000000000000000000010001000100000000000000000000000000000000000000000000000000000000000000000001000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000000000001000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000 (allTrees 13) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check14 : Unique (allTrees 14) :=
  checked 15001 0x10000000000010003000000020000000000000002000000000000000200020001000000000000000000000000000000020000000000000004000000020001000000000000000000000000000100010000000000010001000000000000000300010000000400010001000000010002000200010006000000000000000200000000000000000002000000010000000000000000000100000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000001000100000001000200000000000000010000000100000000000000000000000100010001000000000000000000000000000000000000000000000000000000020000000000000001000000000000000000000000000000000003000000010000000000000001000300010001000000000000000000000000000300000001000300010000000000000000000100040000000000010000000100010000000000000002000000000000000000000000000100000000000000010000000100010000000000000000000000010000000000000000000000000000000000000000000000000002000000000000000000010000000000000001000500000001000000020000000000020001000200000002000100000000000000000003000000000000000000010000000000000000000700010000000000000004000000000000000000000000000000050000000000000001000000000002000000000001000300000003000000010000000000010000000000020000000100010004000000010000000000010001000000000003000000000002000000020001000000010000000100000000000000000000000200000000000000000001000000000000000000010000000000000002000100010001000000000000000000000002000000020000000000000000000000000000000100000001000000020001000000010001000000000001000000010000000100070000000100000000000000000000000300000000000100000001000000000000000000000001000100010001000000000003000100000002000000000001000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000300000001000000000000000000010001000000000000000200020000000000000000000100000001000000000000000100000001000000000000000200010000000000010000000200000001000000000001000000000000000000000000000200000000000000010000000000010000000000010000000000000000000100020000000200000000000100000000000000000000000000000000000000000001000000000000000000000000000000000003000000010000000000000000000100000000000100010001000000010001000000010000000000010001000000000000000000000000000000000000000200000001000200000002000000000000000000000000000000000000000000010000000100000000000000000000000100000003000000000001000000010000000000000002000000020000000100000000000000020001000000000000000400000000000000000000000000000002000000000000000000010000000000000000000000000000000000000000000200040005000000020000000100000000000000000000000200000000000000000000000000020000000200000000000000000000000000000000000000000000000000000000000200000000000100000000000000000000000000000001000000000000000100000001000000000001000100000000000000000001000000000000000000000000000000010000000100040000000000010001000000000001000200000000000000000000000000010000000000030000000100000000000000000001000000010000000000010000000000010000000000000000000000010000000000000000000100000002000100000001000000000000000100000002000000040000000000000000000000000000000200000001000000000000000000000000000100010000000100000000000000020000000100020001000000000000000200000000000000000000000200000000000000000000000100000000000000000001000000010000000000000000000000000001000000000000000000000000000000020000000000000000000100000000000000000001000000000000000000000000000000000001000100010000000100000000000000000000000000000000000000000001000000000000000000030000000000010000000200020001000000010000000100000000000100010000000000000000000000000000000000000001000000000000000000000001000000000000000000000000000000000000000800000000000000010000000200000000000100000001000000000000000000000000000000000001000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000020003000000000000000100010000000000000000000200000000000000000001000100010000000000020000000100020000000000000000000000000000000000010000000000000002000000000000000000000000000000000000000000000000000000020000000000000000 (allTrees 14) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check15 : Unique (allTrees 15) :=
  checked 15007 0x1a0003000e00090001000100110064000000160001000600190008001d001f00000004000000050015000d002a0019000500590000000e000600090000009c000000040013001b000800000004001f006a001400180012007e00e90002001200040002000700040024000400120000000c0015000d00000014000500000003003e000c000300000005000c000c003d002b0008000900020018000600010019001700020023006200010007000a000d002e000e0025000f0030001600050004005100040007000c004e000c00030002001b00000026000100230028001a0052001d00020006000300040015000100000004000500000002001e00010006000000190001003a00000009000400020006000f0003000b0000000800050001001a001d000a0005000c00020007002800010026000400010032000c004f00000027002c0002002a00030009003600100050001000070005000200310017000300640001002f000300040003000d00020004000000000003000200070000000000020014000b000000150000001a00080049007e00030005005800020008003500080008005b001900080009002f00300002001c001300080063005100000002000a005d000e0000000400110001001d000e000100010023000d004c000000010000001a00030031003c00010021000900000000001a000e0006000500240010000200090001002d0000000c002200070003001700080017000400000001001b00110011001b000b0001001100010000000b00170000001000010014000f0021002b0000001a000000280000001a001d001e00010014000100020002001d00500027000d0000000400010002000d000300160022000200140011000000130002000a001000000000000100010001001a001d0003005a00090067000100230005002b0000000200000007002100010051000100020007006f0000000d000000000005000c00120012000200310001001d0002005300060000000f006a002d0007003300030013001e000b0007008f000200290001002300000001002a00050001000400000015000000010000000700000011001100000019001300010003000900030002004500000001000d0017000400000016000f0037000000030006002d0000000100140011001400020002001f0002002d000b000a002d0058000700050000000f00040000000b00050000000900050006001100230016000500010012000500000011001500060010000c000e0000000b000100040043000c000400000008006b0013000c000e004c001f0006000600010002002b00200000000000000034000700010001001b00140008000100020004002300070000001600140007000000010022000c000900000003000800140001000b000b00020021000000210007002100000003001d000900030047000e000e0003000f0000000e000f0010002700040004002400040004008f005100040002003b00000004000100050006000900000000000400010008000500070008000300060000000c000c001e002c000000250011000a000600030021001d0008000100040014000d0016000d0001000300070004000100060003000400070005000100010001000300040056000000290015002100350007000000180024001800000009000400020004000e000500090023002c000a000a00090004001a0001000b000e002300190019000b00160002000d004b0000000b001300150002002600000016000a0000000c0000001900080000000200020007001000100007000c002100040005000b00000015000f001c0000001200000007000b000d00010001000f000d005f000000020000001300000016000100050014001a000100010009000e00000000004100020000000300200000000a00060000000500000004000c002c000400130002002a0001001f00150000000b001c00180018000800330005001000140000000f000b000b000000120006000000000010000b000100030000000e0022000500010000001e003700010004000b0000000e000300140006000c001f000a00000003000a0002000200000000000600040001000200040000000f000000010001001700060010001a0004000d00010001000e000800140001000a000700000000000c0002000100150001000300020065000800030000000f002e00030002000000170000000000130006000c000100060030000000060003000d00020005000d0000000200090007002600120013000300030003000300020002000a000200010000000c000a0001001e000000320001001f00030009000500020005002b00070000002e00000003000a000000030003000f00090002000e00050007001a003d0004000e00030004000200070048000d00030001000400000002001d00020005000b0006002400030005000400000000001d000b00020002000300000001000200250002000a00030006000100000026001700140017000e000000000000000700030008000100060000000c0001003a0003000100000000000d0000000f0001000a000700030016002a0002000100030003004d000200000004000000040000000700040014000a001100320000000c0020000e00100004000a0000000200060004000200000006000b000600110007004400040000001a000000020000000000040007000a0000000500030000005700190010001f00170019000000000000000b000b001b0000000c0021000e00030000001200080004000000040000004400100004001f00000006000b (allTrees 15) (by decide +kernel)

theorem distinct (n : ℕ) (lo : 8 ≤ n) (hi : n ≤ 15) : Unique (allTrees n) := by
  have : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15

end W35

theorem OMA.solution : OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H1_R1.H1 := by
  intro V W _ _ G H hn hl hu hg hh _ _ _ _ _ _ hc
  obtain ⟨r,a,ha,hma⟩ := W35.cover hg _ rfl hl
  obtain ⟨s,b,hb,hmb⟩ := W35.cover hh _ hn.symm hl
  have he : W35.key a = W35.key b :=
    (W35.evalKey ha).trans ((W35.invariant hc).trans (W35.evalKey hb).symm)
  have eq := W35.distinct _ hl hu a hma b hmb he
  subst b
  exact W35.iso ha hb

